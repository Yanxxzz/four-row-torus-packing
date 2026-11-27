"""Report the exact packing chromatic number of C4 x Cq and an optional witness."""
import argparse
import json
from pathlib import Path

import blocks
import strip_upper


HERE = Path(__file__).resolve().parent


def completion(q, k):
    """Complete finite backtracking using only the defining distance constraints."""
    cells = 4 * q
    forbidden = []
    for color in range(1, k + 1):
        offsets = set()
        for dr in range(4):
            reach = color - min(dr, 4 - dr)
            for dc in range(-reach, reach + 1):
                if dr or dc % q:
                    offsets.add((dr, dc % q))
        forbidden.append(offsets)

    def place(domains, vertex, color):
        bit = 1 << (color - 1)
        row, column = divmod(vertex, q)
        new = domains.copy()
        new[vertex] = bit
        for dr, dc in forbidden[color - 1]:
            index = ((row + dr) % 4) * q + ((column + dc) % q)
            new[index] &= ~bit
            if not new[index]:
                return None
        return new

    # A coloring can always be chosen with 1 at (0,0) by recoloring a
    # vertex if 1 is absent and translating the resulting coloring.
    initial = [(1 << k) - 1] * cells
    stack = [(place(initial, 0, 1), 1)]
    while stack:
        domains, assigned = stack.pop()
        if assigned.bit_count() == cells:
            return [[domains[r*q+j].bit_length() for j in range(q)] for r in range(4)]
        v = min((i for i in range(cells) if not (assigned >> i) & 1),
                key=lambda i: domains[i].bit_count())
        choices = domains[v]
        while choices:
            bit = 1 << (choices.bit_length() - 1)
            choices ^= bit
            new = place(domains, v, bit.bit_length())
            if new is not None:
                stack.append((new, assigned | (1 << v)))
    return None


def bounds(q):
    """Use finite tables and infinite constructions without building a width-q grid."""
    if q < 3:
        raise ValueError("A simple cycle has at least three vertices.")
    tables = json.loads((HERE / "finite-table.json").read_text(encoding="utf-8"))
    for entry in tables:
        if q == entry["q"]:
            return entry["k"], entry["k"], lambda: entry["grid"]
    extra = json.loads((HERE / "extra-grid.json").read_text(encoding="utf-8"))
    extra.append(json.loads((HERE / "width25-witness.json").read_text(encoding="utf-8")))
    for path in sorted(HERE.glob("even-*.json")):
        extra.append(json.loads(path.read_text(encoding="utf-8")))
    for entry in extra:
        if q == entry["q"]:
            return entry["k"], entry["k"], lambda: entry["grid"]
    upper = min(k for w, (_, _, k) in strip_upper.families().items()
                if w <= q and (q-w) % 16 == 0)
    if q % 4 == 0 and upper >= 10:
        return 10, 10, lambda: blocks.construct(q)
    def grid():
        _, rows = strip_upper.bound_and_witness(q)
        return [[strip_upper.DIGITS.index(c) for c in row] for row in rows]
    exceptional_lower = {23: 12, 30: 11}
    periodic_value = 11 if q % 2 else (9 if q % 16 == 0 else 10)
    lower = exceptional_lower.get(q, periodic_value)
    return lower, upper, grid


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("q", type=int)
    parser.add_argument("--show", action="store_true", help="print an upper-bound witness")
    parser.add_argument("--solve", action="store_true", help="exhaust smaller palettes; may be slow")
    args = parser.parse_args()
    lo, hi, build = bounds(args.q)
    witness = None
    if args.solve:
        for palette in range(lo, hi):
            print(f"Searching palette 1..{palette}", flush=True)
            witness = completion(args.q, palette)
            if witness is not None:
                blocks.check_torus(witness, palette)
                hi = palette
                break
        lo = hi
    print(f"q={args.q}: exact {hi}" if lo == hi else f"q={args.q}: {lo} <= optimum <= {hi}")
    if args.show:
        rows = build() if witness is None else witness
        blocks.check_torus(rows, hi)
        for row in rows:
            print(*row)
