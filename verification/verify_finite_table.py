"""Recompute both sides of every exact value at widths 3 through 19."""
import json
from collections import deque
from pathlib import Path
from enumerate_four import decision

VALUES = (8, 7, 10, 11, 12, 9, 12, 13, 14, 11, 13, 13, 13, 9, 12, 13, 13)


def fewest_steps(start, q):
    seen = {start: 0}
    queue = deque([start])
    while queue:
        r, j = queue.popleft()
        for nxt in (((r+1) % 4,j), ((r-1) % 4,j), (r,(j+1) % q), (r,(j-1) % q)):
            if nxt not in seen:
                seen[nxt] = seen[r,j] + 1
                queue.append(nxt)
    return seen


def check_grid(grid, q, k):
    if len(grid) != 4 or any(len(r) != q for r in grid):
        raise ValueError("Unexpected shape")
    for r, row in enumerate(grid):
        for j, c in enumerate(row):
            if not 1 <= c <= k:
                raise ValueError("Color outside palette")
            for point, d in fewest_steps((r,j),q).items():
                if 0 < d <= c and grid[point[0]][point[1]] == c:
                    raise ValueError(f"Conflict on color {c}")


if __name__ == "__main__":
    records = []
    for q, k in enumerate(VALUES, 3):
        orbits, impossible = decision(q, k-1)
        if impossible is not None:
            raise ValueError(f"Found a coloring below the claimed minimum at q={q}")
        _, witness = decision(q, k)
        check_grid(witness, q, k)
        records.append(dict(q=q, k=k, lower_orbits=orbits, grid=witness))
        print(q, k, orbits, flush=True)
    # The same distance tests can check any independently supplied witness.
    path = Path(__file__).with_name("finite-table.json")
    if path.exists():
        catalog = json.loads(path.read_text(encoding="utf-8"))
        if [(w["q"], w["k"]) for w in catalog] != [(w["q"], w["k"]) for w in records]:
            raise ValueError("Table mismatch")
        for row in catalog:
            check_grid(row["grid"],row["q"],row["k"])
    else:
        path.write_text(json.dumps(records, indent=1) + "\n", encoding="utf-8")
    print("All 17 exact finite values verified.")
