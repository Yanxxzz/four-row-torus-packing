"""Verify the distance tables that force a seven-column motif in an eight-color strip."""
from itertools import combinations_with_replacement, product

from certificate_parity import MASKS, ROW_MAPS, canonical, dominated, encoded

# A hexadecimal digit is a set of rows. For weights, four decimal digits give
# the values in rows 0,...,3 of one column.
SHAPES = (
    ("a7da5", (3, 2, 2, 1, 1, 1, 1)),
    ("5a5fa", (3, 2, 2, 1, 1, 1, 1)),
    ("ad7da5", (4, 3, 2, 2, 1, 1, 1)),
    ("d7d7", (3, 2, 2, 1, 1, 1, 1)),
    ("7da5a7d7", (5, 4, 3, 2, 2, 2, 2)),
    ("eb5a5beb", (5, 4, 3, 2, 2, 2, 2)),
)
WEIGHTS = (
    ("141a5a5a", None, "0111 2202 0222 2020 0101 0000 0000 0000", (5, 4, 3, 2, 2, 2, 2)),
    ("14a5a528", None, "0111 1101 2020 0202 2020 0202 1011 1110", (7, 6, 4, 3, 3, 2, 2)),
    ("14a5a5a5", True, "0011 1102 2020 0202 2020 0102 1010 0001", (6, 6, 2, 3, 2, 2, 2)),
    ("14a5a5a5", False, "0322 3402 4040 0404 4030 0302 2020 0200", (13, 11, 6, 6, 5, 4, 4)),
)
SCHEDULES = (
    ("23 46 23 57 23 48 23 56", ()),
    ("23 46 23 58 23 47 23 56", ()),
    ("23 46 25 37 28 34 25 36", (2, 4, 6, 2)),
    ("23 46 25 38 27 34 25 36", (2, 4, 6, 2)),
    ("24 36 25 37 24 38 25 36", (0, 2, 4, 0)),
    ("24 36 25 37 28 34 25 36", (2, 4, 6, 2)),
    ("24 36 25 38 24 37 25 36", (0, 2, 4, 0)),
    ("24 36 25 38 27 34 25 36", (2, 4, 6, 2)),
    ("26 34 25 37 28 34 25 36", (1, 3, 5, 1)),
)


def distance(v, w):
    j, r = v
    k, s = w
    return abs(j - k) + min((r - s) % 4, (s - r) % 4)


def masks(word):
    return tuple(int(m, 16) for m in word)


def set_of_sites(word):
    return {(j, r) for j, m in enumerate(word) for r in range(4) if m & (1 << r)}


def capacity(weights, label):
    """Longest weighted sequence, keeping the final site and the preceding unit gap."""
    states = {}
    for v, weight in sorted(weights.items()):
        j, _ = v
        best = {False: weight}
        for (u, last_unit), score in states.items():
            gap = j - u[0]
            if gap == 0 or distance(u, v) <= label:
                continue
            unit = gap == 1
            if label == 2 and unit and last_unit:
                continue
            best[unit] = max(best.get(unit, 0), score + weight)
        states.update({(v, unit): score for unit, score in best.items()})
    return max(states.values(), default=0)


def shape_images(word):
    for sign, offset in product((-1, 1), range(4)):
        rotated = tuple(sum(1 << ((offset + sign * r) % 4) for r in range(4) if m & (1 << r))
                        for m in word)
        yield rotated
        yield rotated[::-1]


def contains_shape(first, shape):
    for j in range(len(first) - len(shape) + 1):
        if all((mask & first[j + k]) == 0 for k, mask in enumerate(shape)):
            return True
    return False


def first_masks():
    """Saturate label one and take the half with at least six ones first."""
    full = {(j, r): 1 for j in range(8) for r in range(4)}
    assert tuple(capacity(full, i) for i in range(2, 9)) == (6, 4, 3, 2, 2, 2, 2)
    for shape, bounds in SHAPES:
        weights = {v: 1 for v in set_of_sites(masks(shape))}
        assert tuple(capacity(weights, i) for i in range(2, 9)) == bounds
        assert sum(bounds) < len(weights)
        print(f"Vacancy shape {shape}: {len(weights)} sites, capacities", *bounds)
    excluded = {s for word, _ in SHAPES[:4] for s in shape_images(masks(word))}
    prefixes = {()}
    sizes = []
    for _ in range(8):
        extended = set()
        for word, m in product(prefixes, MASKS):
            if word and (word[-1] & m or not dominated(word[-2] if len(word) > 1 else 0, word[-1], m)):
                continue
            new = word + (m,)
            if len(new) == 8 and not dominated(new[-2], m, 0):
                continue
            for width, minimum in ((4, 6), (8, 11)):
                possible = sum(x.bit_count() for x in new[:width]) + 2 * max(0, width - len(new))
                if possible < minimum:
                    break
            else:
                if not any(contains_shape(new, s) for s in excluded):
                    extended.add(min(tuple(t[x] for x in new) for t in ROW_MAPS))
        prefixes = extended
        sizes.append(len(prefixes))
        print(f"Length {len(sizes)}:", *sorted(encoded(word) for word in prefixes))
    assert sizes == [3, 4, 6, 8, 11, 12, 14, 7]
    print("First-color prefixes:", *sizes)
    reps = {encoded(canonical(word)) for word in prefixes}
    assert reps == {"141a5a14", "141a5a41", "141a5a5a", "14a5a528", "14a5a5a5", "5a5a5a5a"}
    print("First-color representatives:", *sorted(reps))
    for word in list(reps):
        if any(contains_shape(masks(word), s) for shape, _ in SHAPES[4:] for s in shape_images(masks(shape))):
            reps.remove(word)
    for name, condition, digits, bounds in WEIGHTS:
        assert name in reps
        weights = {(j, r): int(d) for j, col in enumerate(digits.split()) for r, d in enumerate(col) if d != '0'}
        assert set_of_sites(masks(name)).isdisjoint(weights)
        actual = []
        for label in range(2, 9):
            values = dict(weights)
            fixed = 0
            x = (0, 1)
            if condition is True and label == 4:
                fixed = values.get(x, 0)
                values = {v: w for v, w in values.items() if distance(x, v) > label}
            elif (condition is True and label != 4) or (condition is False and label == 4):
                values.pop(x, None)
            actual.append(fixed + capacity(values, label))
        assert tuple(actual) == bounds and sum(actual) < sum(weights.values())
        case = {None: "", True: " with 4 in row 1 of column 0", False: " without 4 in row 1 of column 0"}[condition]
        print(f"Mask {name}{case}: weight {sum(weights.values())} > capacity {sum(actual)}")
    assert reps == {name for name, *_ in WEIGHTS} | {"5a5a5a5a"}


def support_orbit(supports):
    """Exchange the two colors of each equal-gap pair and reverse all columns."""
    def sorted_pairs(seq):
        pairs = [pair for i in range(0, len(seq) - 1, 2) for pair in sorted(seq[i:i + 2])]
        return tuple(pairs) + (seq[-1],)
    reflected = tuple(tuple(7 - j for j in reversed(s)) for s in supports)
    return min(sorted_pairs(supports), sorted_pairs(reflected))


def projected_schedules():
    def supports(gap):
        return [tuple(j for j in range(8) if bits & (1 << j)) for bits in range(256)
                if all((bits & (bits << d)) == 0 for d in range(1, gap))]

    families = {support_orbit((s,)) for s in supports(8)}
    for gap, width, expected in ((6, 4, 5), (4, 2, 9), (2, 1, 9)):
        candidates = set()
        pairs = list(combinations_with_replacement(supports(gap), 2))
        for tail, (a, b) in product(families, pairs):
            sets = (a, b) + tail
            counts = [sum(j in s for s in sets) for j in range(8)]
            if max(counts) <= 2 and all(sum(counts[j:j+width]) >= 2 for j in range(9-width)):
                candidates.add(support_orbit(sets))
        families = candidates
        assert len(families) == expected
        print("Minimum gap", gap, "gives", expected, "support orbits")
    return families


def motifs(a, b):
    return ((a, 0, b, 1), (1, 3, 1, 2), (9-a, 1, 13-b, 1), (1, 2, 1, 3),
            (8, 1, a, 1), (1, 3, 1, 2), (b, 0, 9-a, 1))


def check_rows():
    expected = projected_schedules()
    decoded = set()
    solutions = set()
    for number, (word, cycle) in enumerate(SCHEDULES, 1):
        cols = [tuple(map(int, pair)) for pair in word.split()]
        sets = tuple(tuple(j for j, pair in enumerate(cols) if k in pair) for k in range(2, 9))
        decoded.add(support_orbit(sets))
        edges = {}
        for k, sites in enumerate(sets, 2):
            for u, v in zip(sites, sites[1:]):
                if v-u == 2*(k//2):
                    edges[u, v] = 1 ^ cols[u].index(k) ^ cols[v].index(k)
        if cycle:
            signs = [edges[tuple(sorted((u, v)))] for u, v in zip(cycle, cycle[1:])]
            assert sum(signs) % 2 == 1
            route = "-".join(map(str, cycle))
            terms = "+".join(map(str, signs))
            print(f"Schedule {number}, cycle {route}: {terms} = 1 modulo 2")
        else:
            # One orientation in each row-parity pair determines all other slots.
            orientations = [bits for bits in product(range(2), repeat=8)
                            if all(bits[u] ^ bits[v] == sign for (u, v), sign in edges.items())]
            assert len(orientations) == 4
            print(f"Schedule {number}: {len(orientations)} row-slot orientations")
            for bits, swaps in product(orientations, product(range(2), repeat=3)):
                board = []
                for j, pair in enumerate(cols):
                    col = [1] * 4
                    for t, k in enumerate(pair):
                        col[j % 2 + 2*(t ^ bits[j])] = k if k == 8 else k ^ swaps[k//2-1]
                    board.append(tuple(col))
                solutions.add(tuple(board))
    assert len(decoded) == len(SCHEDULES) and decoded == expected
    forms = set()
    for a, b, left in product((4, 5), (6, 7), (False, True)):
        m = tuple(tuple(x or 1 for x in col) for col in motifs(a, b))
        low = ((1, 2, 1, 3),)
        cols = low + m if left else m + low
        for sign, offset in product((-1, 1), range(4)):
            image = tuple(tuple(col[(sign*r+offset) % 4] for r in range(4)) for col in cols)
            forms.update((image, image[::-1]))
        entries = {(j, r): x for j, col in enumerate(cols) for r, x in enumerate(col)}
        assert all(distance(v, w) > i for v, i in entries.items()
                   for w, k in entries.items() if v != w and i == k)
        possible = {v for v, i in entries.items() if i == 1 and
                    any(all(distance(v, w) > k for w, x in entries.items() if x == k) for k in range(2, 9))}
        assert possible <= ({(0, 2), (7, 1)} if left else {(0, 1), (7, 0)})
    assert solutions <= forms
    print("Seven parity contradictions. Both surviving schedules force a motif before recoloring.")


if __name__ == "__main__":
    first_masks()
    check_rows()
