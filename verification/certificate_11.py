"""Independent standard-library certificate that 13 colors fail on C4 x C11."""
from collections import Counter

Q = 11
N = 4 * Q
FULL = (1 << N) - 1
MASKS = (0, 1, 2, 4, 8, 5, 10)


def distance(v, w):
    i, j = abs(v % 4 - w % 4), abs(v // 4 - w // 4)
    return min(i, 4 - i) + min(j, Q - j)


def capacity(c, pool):
    compatible = [sum(1 << w for w in range(v + 1, N) if distance(v, w) > c)
                  for v in range(N)]
    best = 0

    def visit(possible, used):
        nonlocal best
        best = max(best, used)
        while used + possible.bit_count() > best:
            bit = possible & -possible
            possible ^= bit
            visit(possible & compatible[bit.bit_length() - 1], used + 1)

    visit(pool, 0)
    return best


def dominates(a, b, c):
    adjacent = ((b << 1) & 15) | (b >> 3) | (b >> 1) | ((b & 1) << 3)
    return (a | b | c | adjacent) == 15


def arrangements(threshold, word=(5,), weight=2):
    if weight + 2 * (Q - len(word)) < threshold:
        return
    if len(word) == Q:
        if word[-1] & word[0]:
            return
        if all(dominates(word[i-1], word[i], word[(i+1) % Q]) for i in range(Q)):
            yield word
        return
    for mask in MASKS:
        if not (mask & word[-1]):
            yield from arrangements(threshold, word + (mask,), weight + mask.bit_count())


def main():
    whole = tuple(capacity(c, FULL) for c in range(2, 7))
    if whole != (7, 4, 3, 2, 2):
        raise ValueError(whole)
    threshold = N - 7 - sum(whole)
    # An independent first color meeting this threshold contains a double
    # column. Translate columns and rotate rows so its first mask is 0101.
    if threshold <= Q:
        raise ValueError("Double-column normalization not justified.")
    profiles = Counter()
    for word in arrangements(threshold):
        first = sum(mask << (4*i) for i, mask in enumerate(word))
        caps = tuple(capacity(c, FULL ^ first) for c in range(2, 7))
        profiles[first.bit_count(), caps] += 1
        if first.bit_count() + sum(caps) + 7 >= N:
            raise ValueError("Capacity bound failed", word, caps)
    if profiles != {(20, (6, 4, 2, 2, 2)): 28}:
        raise ValueError(profiles)
    print("Global capacities at colors 2..6:", whole)
    print("Threshold for a maximal first class:", threshold)
    print("Anchored maximal candidates by size and complementary capacities:", dict(profiles))
    print("Maximum total capacity with 13 colors: 43 < 44")


if __name__ == "__main__":
    main()
