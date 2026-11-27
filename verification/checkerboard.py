"""Rigidity of nine-colorings with a maximum color-1 class on a four-row torus.

Python 3.10+, standard library. Rows and columns of the even-width torus
remain labeled. Fix one checkerboard to color 1. Each physical column then
has two available sites. Order them by row 0,2 or 1,3, respectively.
"""
from collections import Counter
from itertools import permutations
from math import gcd


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def compatible(earlier, later, gap):
    for row_a, color_a in enumerate(earlier):
        for row_b, color_b in enumerate(later):
            # At odd gaps, the two physical rows always have opposite parity.
            vertical = 1 if gap % 2 else 2 * (row_a != row_b)
            if color_a == color_b and gap + vertical <= color_a:
                return False
    return True


def transfer_graph():
    # Different colors in the same column, because the two sites are distance 2.
    symbols = tuple(permutations(range(2, 10), 2))
    all_symbols = (1 << len(symbols)) - 1
    allowed = {gap: [sum(1 << j for j, b in enumerate(symbols)
                         if compatible(a, b, gap)) for a in symbols]
               for gap in range(1, 9)}

    def next_symbols(word):
        mask = all_symbols
        for gap, sym in enumerate(reversed(word), 1):
            mask &= allowed[gap][sym]
        return indices(mask)

    words = [()]
    sizes = []
    for length in range(1, 9):
        words = [w + (s,) for w in words for s in next_symbols(w)]
        sizes.append(len(words))
    ids = {w: i for i, w in enumerate(words)}
    edges = [[ids[w[1:] + (s,)] for s in next_symbols(w)] for w in words]
    return symbols, words, edges, sizes


def components(edges):
    """Kosaraju's algorithm; the two DFS passes use explicit stacks."""
    reverse = [[] for _ in edges]
    for source, neighbors in enumerate(edges):
        for dest in neighbors:
            reverse[dest].append(source)
    seen = set()
    finished = []
    for start in range(len(edges)):
        if start in seen:
            continue
        seen.add(start)
        stack = [(start, iter(edges[start]))]
        while stack:
            vertex, children = stack[-1]
            nxt = next(children, None)
            if nxt is None:
                finished.append(vertex)
                stack.pop()
            elif nxt not in seen:
                seen.add(nxt)
                stack.append((nxt, iter(edges[nxt])))
    seen.clear()
    for start in reversed(finished):
        if start in seen:
            continue
        group = {start}
        seen.add(start)
        stack = [start]
        while stack:
            for prev in reverse[stack.pop()]:
                if prev not in seen:
                    seen.add(prev)
                    group.add(prev)
                    stack.append(prev)
        yield group


def follows_low_template(word, symbols):
    pairs = [symbols[i] for i in word]
    for j, (first, second) in enumerate(pairs):
        low = first <= 3
        if low != (second <= 3):
            return False
        if j and low == (pairs[j-1][0] <= 3):
            return False
        if j >= 2 and low and first == pairs[j-2][0]:
            return False
    return True


def verify_walk_counts(group, edges):
    """Recompute the covering count in the larger graph without the smaller template graph."""
    step = {}
    for start in group:
        paths = Counter({start: 1})
        for _ in range(16):
            following = Counter()
            for u, count in paths.items():
                for v in edges[u]:
                    if v in group:
                        following[v] += count
            paths = following
        step[start] = paths
    if len(group) == 16:
        if any(step[u] != {u: 1} for u in group):
            raise RuntimeError("An alleged 16-cycle failed the return test.")
        return
    if sum(step[u][u] for u in group) != 64:
        raise RuntimeError("Incorrect sixteen-step trace.")
    for u in group:
        for v in group:
            if sum(step[u][j]*step[j][v] for j in group) != 4*step[u][v]:
                raise RuntimeError("Failed the length-32 matrix identity.")


def main():
    symbols, words, edges, sizes = transfer_graph()
    print("Linear word counts, lengths 1..8:", sizes)
    print("Transfer states, arcs:", len(words), sum(map(len, edges)))
    summary = Counter()
    total_components = 0
    cyclic_states = 0
    for group in components(edges):
        total_components += 1
        root = next(iter(group))
        if len(group) == 1 and root not in edges[root]:
            continue
        cyclic_states += len(group)
        if any(not follows_low_template(words[u], symbols) for u in group):
            raise RuntimeError("Found a closed-walk state outside the four templates.")
        verify_walk_counts(group, edges)
        # A directed root-to-v path supplies each level; every closed walk's
        # length telescopes as a sum of the arc differences below.
        levels = {root: 0}
        stack = [root]
        while stack:
            u = stack.pop()
            for v in edges[u]:
                if v in group and v not in levels:
                    levels[v] = levels[u] + 1
                    stack.append(v)
        period = 0
        arcs = 0
        for u in group:
            for v in edges[u]:
                if v in group:
                    arcs += 1
                    period = gcd(period, levels[u] + 1 - levels[v])
        summary[len(group), arcs, period] += 1
    print("All components:", total_components)
    print("Cyclic components (size, arcs, period):", dict(sorted(summary.items())))
    print("Cyclic states satisfying alternating low-color template:", cyclic_states)
    print("16-step matrices: identity on small components; trace 64 and T*T=4*T on large ones.")
    if summary != {(16, 16, 16): 16, (32, 36, 16): 4} or cyclic_states != 384:
        raise RuntimeError("Unexpected cyclic-component profile.")
    print("CHECKERBOARD RIGIDITY VERIFIED")


if __name__ == "__main__":
    main()
