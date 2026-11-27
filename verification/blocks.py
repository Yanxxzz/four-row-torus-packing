"""Check the upper-bound blocks and the 9-color obstruction in the fixed template.

Requires Python 3.8+ and its standard library. Run without flags to reproduce
the full certificate. Run with --show 20 to also print the 4 x 20 coloring.
"""
import argparse
from collections import Counter
from itertools import permutations
from math import gcd


# Each pair supplies the two holes in the corresponding even (1-based)
# column, first row 2, then row 4. X and Y denote colors 10 and 11.
WORDS = {
    12: "45 67 54 XY 76 89",
    16: "45 67 54 98 45 67 54 89",
    20: "45 68 57 X4 96 45 87 64 5X 79",
    24: "45 97 56 84 75 69 X4 57 46 85 74 6X",
    28: "45 67 54 98 46 5X 74 65 98 57 46 X5 74 89",
    36: "45 67 54 98 45 67 54 89 46 5X 74 65 98 57 46 X5 74 89",
}
ALTERNATE_16 = "45 97 54 86 45 79 54 68"


def require(test, message):
    if not test:
        raise ValueError(message)


def tile(width, word=None):
    pairs = []
    for pair in (word or WORDS[width]).split():
        require(len(pair) == 2, "Each symbol must contain two colors")
        pairs.append(tuple(int(char) if char.isdigit() else {"X": 10, "Y": 11}[char]
                           for char in pair))
    require(2 * len(pairs) == width, "Incorrect tile size")
    return pairs


def rows_for(pairs):
    grid = []
    for row in range(4):
        cells = []
        for col in range(2 * len(pairs)):
            if (row + col) % 2:
                color = 1
            elif row % 2 == 0:
                color = 2 + (row // 2 + col // 2) % 2
            else:
                color = pairs[col // 2][row // 2]
            cells.append(color)
        grid.append(cells)
    return grid


def check_torus(grid, palette=10):
    """Independently compare every pair of same-color vertices on the torus."""
    n = len(grid[0])
    groups = {}
    for r, row in enumerate(grid):
        require(len(row) == n, "Rows have unequal lengths")
        for j, c in enumerate(row):
            require(1 <= c <= palette, "Color outside the claimed palette")
            for s, h in groups.setdefault(c, []):
                dr, dj = abs(r-s), abs(j-h)
                distance = min(dr, 4-dr) + min(dj, n-dj)
                require(distance > c, f"Conflict at {(r,j)} and {(s,h)} in color {c}")
            groups[c].append((r,j))


def construct(q):
    if q == 12:
        return rows_for(tile(q))
    if q < 16 or q % 4:
        raise ValueError("q must be a multiple of four, q >= 12")
    if q == 20:
        return rows_for(tile(q))
    base = {0: 16, 4: 36, 8: 24, 12: 28}[q % 16]
    extension = tile(16, ALTERNATE_16) if base == 24 else tile(16)
    return rows_for(tile(base) + extension * ((q-base)//16))


def check_blocks():
    twelve = construct(12)
    check_torus(twelve, palette=11)
    require(sum(c <= 4 for row in twelve for c in row) == 38, "Missing 38-site witness")
    for width in (16, 20, 24, 28, 36):
        check_torus(construct(width))
        expected = 0 if width == 16 else 2
        require(WORDS[width].count("X") == expected, "Incorrect number of sites labeled 10")
    check_torus(construct(16), palette=9)
    alternative = tile(16, ALTERNATE_16)
    check_torus(rows_for(alternative), palette=9)
    check_torus(rows_for(alternative * 2), palette=9)
    for width in (16, 24, 28, 36):
        check_torus(construct(width + 16))
    print("Width-12 witness, six cyclic blocks, five cyclic joins and counts of color 10 passed.")


def high_columns():
    """Build the order-four transfer digraph for colors 4..9."""
    alphabet = tuple(permutations(range(4,10), 2))

    def can_append(previous, pair):
        for delta, earlier in enumerate(reversed(previous), start=1):
            for r, c in enumerate(pair):
                for s, d in enumerate(earlier):
                    if c == d and 2*(delta + (r != s)) <= c:
                        return False
        return True

    words = [()]
    counts = []
    for _ in range(4):
        words = [w + (p,) for w in words for p in alphabet if can_append(w,p)]
        counts.append(len(words))
    ids = {w: i for i,w in enumerate(words)}
    edges = [
        [ids[w[1:] + (p,)] for p in alphabet if can_append(w,p)]
        for w in words
    ]
    print("Linear word counts (lengths 1..4):", counts)
    return edges


def reachable(start, edges):
    seen = {start}
    stack = [start]
    while stack:
        for dest in edges[stack.pop()]:
            if dest not in seen:
                seen.add(dest)
                stack.append(dest)
    return seen


def check_eight_step_walks(component, edges):
    """Check M^8 and M^16 locally by integer walk counting."""
    vertices = sorted(component)
    eight_step = {}
    for origin in vertices:
        counts = Counter({origin: 1})
        for _ in range(8):
            next_counts = Counter()
            for u, count in counts.items():
                for v in edges[u]:
                    if v in component:
                        next_counts[v] += count
            counts = next_counts
        eight_step[origin] = counts
    if len(vertices) == 8:
        for u in vertices:
            require(eight_step[u] == {u: 1}, "8-cycle does not have M^8=I")
        return
    trace = sum(eight_step[u][u] for u in vertices)
    require(trace == 32, "Expected trace 32")
    for source in vertices:
        for target in vertices:
            sixteen = sum(eight_step[source][u] * eight_step[u][target] for u in vertices)
            require(sixteen == 4 * eight_step[source][target], "Expected M^16=4 M^8")


def check_obstruction():
    edges = high_columns()
    reverse = [[] for _ in edges]
    for source, targets in enumerate(edges):
        for target in targets:
            reverse[target].append(source)
    unseen = set(range(len(edges)))
    summary = Counter()
    while unseen:
        root = min(unseen)
        component = reachable(root, edges) & reachable(root, reverse)
        unseen.difference_update(component)
        if len(component) == 1 and root not in edges[root]:
            continue
        # A directed path from root to v gives level[v]. Differences
        # level[u]+1-level[v] telescope around every closed walk.
        level = {root: 0}
        stack = [root]
        while stack:
            u = stack.pop()
            for v in edges[u]:
                if v in component and v not in level:
                    level[v] = level[u]+1
                    stack.append(v)
        divisor = 0
        arcs = 0
        for u in component:
            for v in edges[u]:
                if v in component:
                    divisor = gcd(divisor, level[u]+1-level[v])
                    arcs += 1
        require(divisor == 8, "A cyclic component failed the mod-8 test")
        check_eight_step_walks(component, edges)
        summary[len(component), arcs, divisor] += 1
    require(summary == {(8,8,8): 8, (16,20,8): 2}, "Unexpected component counts")
    print(f"Transfer graph: {len(edges)} states, {sum(map(len,edges))} arcs.")
    print("Cyclic components (vertices, arcs, period):", dict(sorted(summary.items())))
    print("Walk checks passed: M^8=I on small components; trace(M^8)=32 and M^16=4*M^8 on large components.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--show", type=int, metavar="WIDTH")
    args = parser.parse_args()
    check_blocks()
    check_obstruction()
    if args.show is not None:
        grid = construct(args.show)
        for row in grid:
            print(" ".join(str(color) for color in row))
