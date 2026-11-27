"""Can a fixed-template coloring use the label 10 on exactly one vertex?

Cut just before the exceptional pair (10,c), then append four normal pairs.
The Boolean relation for this five-step bridge is combined with ordinary
path relations. Every closed word has its exceptional column at the cut
after a circular shift. Interchanging the two hole rows preserves distances.
"""
from functools import lru_cache
from itertools import permutations

NORMAL = tuple(permutations(range(4, 10), 2))
MARKED = tuple((10, c) for c in range(4, 10))
SYMBOLS = NORMAL + MARKED


def can_follow(a, b, gap):
    return all(c != d or 2 * (gap + (r != s)) > c
               for r, c in enumerate(a) for s, d in enumerate(b))


def positions(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def build_relations():
    after = {(a, gap): sum(1 << b for b, pair in enumerate(SYMBOLS)
                           if can_follow(old, pair, gap))
             for a, old in enumerate(SYMBOLS) for gap in range(1, 5)}
    normal = (1 << len(NORMAL)) - 1
    marked = ((1 << len(SYMBOLS)) - 1) ^ normal

    @lru_cache(None)
    def successors(word, mask):
        for gap, a in enumerate(reversed(word), 1):
            mask &= after[a, gap]
        return tuple((word + (b,))[-4:] for b in positions(mask))

    states = [()]
    for _ in range(4):
        states = [state for w in states for state in successors(w, normal)]
    index = {w: i for i, w in enumerate(states)}
    reverse = [[] for w in states]
    bridge = []
    for i, w in enumerate(states):
        for v in successors(w, normal):
            reverse[index[v]].append(i)
        current = set(successors(w, marked))
        for _ in range(4):
            current = {v for a in current for v in successors(a, normal)}
        bridge.append(sum(1 << index[v] for v in current))
    return reverse, bridge


def union_masks(parts):
    value = 0
    for part in parts:
        value |= part
    return value


def periodic_test():
    reverse, bridge = build_relations()
    # ends_at[u] lists origins of paths of exactly t ordinary steps ending at u.
    ends_at = tuple(1 << i for i in range(len(reverse)))
    history = {}
    possible = []
    while ends_at not in history:
        history[ends_at] = len(possible)
        possible.append(any(row & origins for row, origins in zip(bridge, ends_at)))
        ends_at = tuple(union_masks(ends_at[p] for p in parents) for parents in reverse)
    start = history[ends_at]
    return start, len(possible) - start, possible


def check_one_ten():
    a, b, p = periodic_test()
    if (a, b) != (7, 8) or {t for t, ok in enumerate(p) if ok} != {3, 8, 11, 12}:
        raise ValueError("The single-10 path certificate changed.")
    print("Ordinary Boolean path relation: preperiod", a, "period", b)
    print("Bridge closure (t=0 onwards, n=q/2=t+5):", [int(i) for i in p])


if __name__ == "__main__":
    check_one_ten()
