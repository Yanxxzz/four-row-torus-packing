def members(bits):
    while bits:
        bit = bits & -bits
        yield bit.bit_length() - 1
        bits ^= bit


def color_order(graph, candidates):
    """Greedy proper coloring of a compatibility graph gives clique bounds."""
    order = []
    index = 0
    while candidates:
        index += 1
        group = candidates
        while group:
            bit = group & -group
            vertex = bit.bit_length() - 1
            candidates ^= bit
            group &= ~bit & ~graph[vertex]
            order.append((vertex, index))
    return reversed(order)


def max_clique(graph, possible):
    best = 0

    def extend(candidates, size):
        nonlocal best
        best = max(best, size)
        if size + candidates.bit_count() <= best:
            return
        for v, bound in color_order(graph, candidates):
            if size + bound <= best:
                return
            extend(candidates & graph[v], size+1)
            candidates ^= 1 << v

    extend(possible, 0)
    return best


def cliques_of_size(graph, candidates, need):
    if need == 0:
        yield 0
        return
    if candidates.bit_count() < need:
        return
    for v, bound in color_order(graph, candidates):
        if bound < need:
            return
        bit = 1 << v
        for tail in cliques_of_size(graph, candidates & graph[v], need-1):
            yield bit | tail
        candidates ^= bit


def maximal_first(width, threshold):
    """First column normalized to mask 0101; threshold > width guarantees a double."""
    if threshold <= width:
        raise ValueError("Full column normalization not proved for these parameters")
    patterns = (5, 10, 1, 2, 4, 8, 0)

    def dominates(a, b, c):
        vertical = ((b << 1) & 15) | (b >> 3) | (b >> 1) | ((b & 1) << 3)
        return (a | b | c | vertical) == 15

    next_masks = {(a,b): [c for c in patterns if not (c & b) and dominates(a,b,c)]
                  for a in patterns for b in patterns}

    def extend(col, before, latest, second, mask, size):
        if size + 2*(width-col) < threshold:
            return
        if col == width:
            if not (latest & 5) and dominates(before,latest,5) and dominates(latest,5,second):
                yield mask
            return
        for c in next_masks[before,latest]:
            yield from extend(col+1,latest,c,second,mask | (c << (4*col)),size+c.bit_count())

    for c in patterns:
        if (c & 5) == 0:
            yield from extend(2,5,c,c,5 | (c << 4),2+c.bit_count())


def orbit(mask, width, full):
    cells = [divmod(i, 4) for i in members(mask)]
    for sx in (-1, 1):
        for sy in (-1, 1):
            for dy in range(4):
                image = sum(1 << (4*((sx*x) % width) + (dy+sy*y) % 4) for x,y in cells)
                for _ in range(width):
                    if image & 15 == 5:
                        yield image
                    image = ((image << 4) & full) | (image >> (4*width-4))


