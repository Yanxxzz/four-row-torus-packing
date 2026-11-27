"""Independent cut-and-glue check for the least number of 10s, in the fixed template.

Python 3.10+, standard library. Pass the file containing WORDS and ALTERNATE_16
as the only argument to also check the supplied upper bounds by graph BFS.
The transfer calculation is standalone and uses no external certificate.
"""
import argparse
import ast
from collections import deque
from functools import reduce
from operator import or_
from pathlib import Path
from time import perf_counter


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def ordinary_chain():
    # A pair has its two slots on opposite rows and ordinary colors 4 through 9.
    letters = [(a, b) for a in range(4, 10) for b in range(4, 10) if a != b]
    # Keep a table of the forbidden pairs of letters, indexed by column separation.
    forbidden = set()
    for gap in range(1, 5):
        for x in letters:
            for y in letters:
                for row, color in enumerate(x):
                    if color in y and 2 * (gap + abs(row - y.index(color))) <= color:
                        forbidden.add((x, y, gap))
    def extensions(history):
        for y in letters:
            if not any((x, y, gap) in forbidden for gap, x in enumerate(reversed(history), 1)):
                yield history + (y,)

    words = [()]
    for _ in range(4):
        words = [v for w in words for v in extensions(w)]
    ids = {w: i for i, w in enumerate(words)}
    graph = [[ids[v[1:]] for v in extensions(w)] for w in words]
    return words, graph


def boundary_masks(words):
    # Drop the column with color 10. It would be at 0, with 10 on top.
    # Each F stores columns +1..+4; L stores columns -4..-1.
    # A bit in boundary[F] marks an L which can close around the deleted column.
    all_words = (1 << len(words)) - 1
    at_left = {}
    for i, left in enumerate(words):
        for j, pair in enumerate(reversed(left), 1):
            for row, color in enumerate(pair):
                key = (j, row, color)
                at_left[key] = at_left.get(key, 0) | (1 << i)

    def acceptable_left_for_center(color):
        bad = 0
        for j in range(1, 5):
            for row in (0, 1):
                if 2 * (j + 1 - row) <= color:
                    bad |= at_left[j, row, color]
        return all_words ^ bad

    center = {c: acceptable_left_for_center(c) for c in range(4, 10)}
    boundary = []
    for first in words:
        available = set(center)
        bad = 0
        for i, pair in enumerate(first, 1):
            for row, c in enumerate(pair):
                if 2 * (i + 1 - row) <= c:
                    available.discard(c)
                for j in range(1, 5):
                    for other in (0, 1):
                        if 2 * (i + j + abs(row - other)) <= c:
                            bad |= at_left[j, other, c]
        some_center_color = reduce(or_, (center[c] for c in available), 0)
        boundary.append(some_center_color & (all_words ^ bad))
    return boundary


def verify_lower():
    words, graph = ordinary_chain()
    boundary = boundary_masks(words)
    # powers[k][i] contains endpoints of ordinary paths of exactly k steps from i.
    # k = q/2 - 5 when joining across a single 10. k = q/2 with no cuts or 10s.
    powers = [tuple(1 << i for i in range(len(words)))]
    while True:
        old = powers[-1]
        new = tuple(reduce(or_, (old[v] for v in neighbors), 0) for neighbors in graph)
        if new in powers:
            start = powers.index(new)
            period = len(powers) - start
            break
        powers.append(new)
    ordinary = [any(bits & (1 << i) for i, bits in enumerate(power)) for power in powers]
    single = [any(bits & closing for bits, closing in zip(power, boundary)) for power in powers]
    require((start, period) == (7, 8), "unexpected Boolean period")
    # Finite tables and the repeat prove these statements for every n = q/2 >= 8.
    for n in range(8, max(8, start + 5) + period):
        def value(table, k):
            return table[k if k < start else start + (k - start) % period]
        if n % 2 == 0:
            require(value(ordinary, n) == (n % 8 == 0), ("zero 10s", n))
            require(value(single, n - 5) == (n % 8 == 0), ("one 10", n))
    print("Ordinary four-pair states, edges:", len(words), sum(map(len, graph)))
    print("Compatible ordered endpoint pairs around one deleted 10-column:", sum(x.bit_count() for x in boundary))
    print("Boolean ordinary path powers: preperiod", start, "period", period)
    print("k with a closed ordinary path in 0..14:", [i for i, b in enumerate(ordinary) if b])
    print("k with closure across the deleted column in 0..14:", [i for i, b in enumerate(single) if b])


def check_witnesses(source):
    constants = {}
    for stmt in ast.parse(source.read_text(encoding="utf-8-sig")).body:
        if isinstance(stmt, ast.Assign) and len(stmt.targets) == 1 and isinstance(stmt.targets[0], ast.Name):
            name = stmt.targets[0].id
            if name in {"WORDS", "ALTERNATE_16"}:
                constants[name] = ast.literal_eval(stmt.value)
    words = dict(constants["WORDS"])
    words["alternative"] = constants["ALTERNATE_16"]

    def check(pieces, target):
        pairs = [p for name in pieces for p in words[name].split()]
        q = 2 * len(pairs)
        require(q == sum(16 if k == "alternative" else k for k in pieces), "wrong width")
        # Independent fill from the 4 x 4 low-color tile; 0 denotes a hole.
        low = ((2, 1, 3, 1), (1, 0, 1, 0), (3, 1, 2, 1), (1, 0, 1, 0))
        labels = []
        for r in range(4):
            for c in range(q):
                base_label = low[r][c % 4]
                labels.append(base_label or "0123456789XY".index(pairs[c // 2][(r - 1) // 2]))
        require(labels.count(10) == target and max(labels) <= 10, ("multiplicity", pieces))
        for origin, color in enumerate(labels):
            seen = {origin}
            queue = deque([(origin, 0)])
            while queue:
                v, d = queue.popleft()
                if v != origin:
                    require(labels[v] != color, ("distance", pieces, origin, v, d))
                if d == color:
                    continue
                r, c = divmod(v, q)
                for u in (((r + 1) % 4) * q + c, ((r - 1) % 4) * q + c,
                          r * q + (c + 1) % q, r * q + (c - 1) % q):
                    if u not in seen:
                        seen.add(u)
                        queue.append((u, d + 1))

    singles = [(16,), (20,), (24,), (28,), (36,), ("alternative",)]
    joins = [(16, 16), ("alternative", "alternative"), (24, "alternative"), (28, 16), (36, 16)]
    for name in singles + joins:
        check(name, 2 if any(c in (20, 24, 28, 36) for c in name) else 0)
    print("BFS passed on", len(singles), "single blocks and", len(joins), "ordered cyclic joins.")
    print("Every block is at least 16 physical columns wide. A forbidden path of at most 10")
    print("edges meets at most one distinct seam, so these joins cover arbitrary repetitions.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("blocks", nargs="?", type=Path)
    args = parser.parse_args()
    then = perf_counter()
    verify_lower()
    if args.blocks:
        check_witnesses(args.blocks)
    print(f"Elapsed seconds: {perf_counter() - then:.3f}")
