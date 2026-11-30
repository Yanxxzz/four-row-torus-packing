"""Count labeled packing colorings of C4 x Cq into {1,...,9}, for 3 <= q <= 9."""

from math import perm


def torus_distance(q, left, right):
    left_col, left_row = divmod(left, 4)
    right_col, right_row = divmod(right, 4)
    dc = abs(left_col - right_col)
    dr = abs(left_row - right_row)
    return min(dc, q - dc) + min(dr, 4 - dr)


def separated_sets(q, label):
    """List every admissible set of vertices for this label, grouped by cardinality."""
    size = 4 * q
    compatible = [
        sum(1 << v for v in range(size) if torus_distance(q, u, v) > label)
        for u in range(size)
    ]
    by_size = []

    def extend(chosen, candidates):
        length = chosen.bit_count()
        if length == len(by_size):
            by_size.append([])
        by_size[length].append(chosen)
        while candidates:
            bit = candidates & -candidates
            candidates ^= bit
            vertex = bit.bit_length() - 1
            extend(chosen | bit, candidates & compatible[vertex])

    extend(0, (1 << size) - 1)
    return by_size


def count_by_classes(q):
    """Count disjoint low-color classes, then inject uncovered vertices into high labels."""
    diameter = 2 + q // 2
    families = [separated_sets(q, label) for label in range(1, diameter)]
    # Every label from the diameter through 9 can occur at most once.
    singleton_labels = 10 - diameter
    capacity = [singleton_labels] * (len(families) + 1)
    for index in reversed(range(len(families))):
        capacity[index] = capacity[index + 1] + len(families[index]) - 1

    def fill(index, free):
        remaining = free.bit_count()
        if index == len(families):
            return perm(singleton_labels, remaining) if remaining <= singleton_labels else 0
        minimum = max(0, remaining - capacity[index + 1])
        total = 0
        for group in families[index][minimum:]:
            for sites in group:
                if sites & free == sites:
                    total += fill(index + 1, free ^ sites)
        return total

    return fill(0, (1 << (4 * q)) - 1)


if __name__ == "__main__":
    for width in range(3, 10):
        print(width, count_by_classes(width), flush=True)
