"""Reproduce the two finite-profile tables at widths 11 and 23."""
from collections import Counter
from certificate_11 import arrangements
from packing_sets import maximal_first, max_clique, orbit


def pack(word):
    return sum(mask << (4 * j) for j, mask in enumerate(word))


def width_eleven():
    full = (1 << 44) - 1
    groups = Counter(min(orbit(pack(w), 11, full)) for w in arrangements(19))
    representatives = {"5a5a5a5a5a0": 10, "5a5a5a5a528": 18}
    for word, expected in representatives.items():
        first = pack(int(digit, 16) for digit in word)
        count = groups.pop(min(orbit(first, 11, full)))
        if count != expected:
            raise ValueError((word, count))
        print("q=11", word, "anchored words", count)
    if groups:
        raise ValueError("Additional orbit at width 11")


def width_twenty_three():
    q = 23
    vertices = range(4 * q)
    full = (1 << len(vertices)) - 1

    def distance(a, b):
        h, r = abs(a // 4 - b // 4), abs(a % 4 - b % 4)
        return min(h, q-h) + min(r, 4-r)

    graphs = [[sum(1 << y for y in vertices if distance(x,y) > i)
               for x in vertices] for i in range(2, 12)]
    # Vertex transitivity lets us fix one vertex in a maximum color class.
    threshold = 4*q - sum(1 + max_clique(g, g[0]) for g in graphs)
    seen, shapes = set(), Counter()
    orbits = 0
    for first in maximal_first(q, threshold):
        if first in seen:
            continue
        orbits += 1
        seen.update(orbit(first, q, full))
        free = full ^ first
        caps = tuple(max_clique(g, free) for g in graphs)
        if sum(caps) >= free.bit_count():
            shapes[free.bit_count(), caps] += 1
    if orbits != 370 or shapes != {(48, (12,10,6,5,4,3,2,2,2,2)): 2}:
        raise ValueError((orbits, shapes))
    for (free, caps), multiplicity in shapes.items():
        print("q=23", orbits, "candidate orbits;", multiplicity,
              "survive with", free, "vacancies and capacities", caps)


if __name__ == "__main__":
    width_eleven()
    width_twenty_three()
