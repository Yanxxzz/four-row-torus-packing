"""Cross-check the reported sequence and constructed grids by graph traversal."""
from collections import deque
from pathlib import Path
import re

from calculator import bounds


SMALL = (
    (8, 7, 10, 11, 12, 9, 12),
    (13, 14, 11, 13, 13, 13, 9),
    (12, 13, 13, 10, 11, 11, 12),
    (10, 11, 10, 11, 10, 11, 11),
)


def expected(q):
    if q <= 30:
        block, offset = divmod(q - 3, 7)
        return SMALL[block][offset]
    if q % 2:
        return 11
    return 9 if q % 16 == 0 else 10


def distances_from_origin(q):
    # Translation carries this distance map to any starting cell.
    origin = (0, 0)
    d = {origin: 0}
    queue = deque([origin])
    while queue:
        r, j = queue.popleft()
        for dr, dj in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            cell = (r + dr) % 4, (j + dj) % q
            if cell not in d:
                d[cell] = d[r, j] + 1
                queue.append(cell)
    if len(d) != 4*q:
        raise ValueError("Graph traversal missed a vertex")
    return d


def check(q):
    answer = expected(q)
    lower, upper, construct = bounds(q)
    if (lower, upper) != (answer, answer):
        raise ValueError((q, lower, upper, answer))
    grid = construct()
    if len(grid) != 4 or any(len(row) != q for row in grid):
        raise ValueError(("shape", q))
    if {v for row in grid for v in row} != set(range(1, answer + 1)):
        raise ValueError(("palette", q))
    d = distances_from_origin(q)
    balls = {
        c: [(offset, steps) for offset, steps in d.items() if 0 < steps <= c]
        for c in range(1, answer + 1)
    }
    for r, row in enumerate(grid):
        for j, color in enumerate(row):
            for (dr, dj), steps in balls[color]:
                if grid[(r + dr) % 4][(j + dj) % q] == color:
                    raise ValueError(("distance", q, r, j, color, steps))


def check_manuscript(style):
    data = style.read_text(encoding="utf8")
    section = data.split(r"\newcommand{\classificationtable}", 1)[1]
    section = section.split(r"\bottomrule", 1)[0]
    for i, row in enumerate(SMALL):
        start = 3 + 7*i
        match = re.search(r"(?m)^\s*\$" + str(start) + r"\$\s*&([^\\]+)", section)
        if match is None or tuple(map(int, re.findall(r"\d+", match[1]))) != row:
            raise ValueError(("typeset table", start))


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--style", type=Path, help="also check the LaTeX table in fourrow.sty")
    args = parser.parse_args()
    if args.style:
        check_manuscript(args.style)
        print("PASS: all 28 typeset finite entries agree with the checked table.")
    for q in range(3, 257):
        check(q)
    print("PASS: all 254 circumferences from 3 through 256 match the formula and have a distance-checked witness.")
