"""Small exact covering certificate for the fixed first-color defect words."""
from itertools import product


def maximal_sets(graph):
    """Enumerate maximal cliques of the compatibility graph with pivoting."""
    def search(chosen, possible, done):
        if not possible:
            if not done:
                yield chosen
            return
        union = possible | done
        pivot = max(bits(union), key=lambda i: (possible & graph[i]).bit_count())
        for i in bits(possible & ~graph[pivot]):
            bit = 1 << i
            yield from search(chosen | bit, possible & graph[i], done & graph[i])
            possible ^= bit
            done |= bit
    yield from search(0, (1 << len(graph)) - 1, 0)


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def free_graphs(word):
    sites = [(j, r) for j, m in enumerate(word) for r in range(4) if not (m >> r) & 1]
    ds = [[abs(j-k)+min((r-s)%4, (s-r)%4) for k, s in sites] for j, r in sites]
    return sites, {c:[sum(1<<j for j,d in enumerate(ds[i]) if d>c)
                      for i in range(len(sites))] for c in range(2,11)}


def maximum_union(packs):
    unions={0}
    for options in packs:
        unions={a|b for a,b in product(unions,options)}
    return max(s.bit_count() for s in unions)


if __name__=='__main__':
    for word in [(5,2,8,2,8,5),(5,2,8,1,4,1,10)]:
        sites,graphs=free_graphs(word)
        packs={c:list(maximal_sets(g)) for c,g in graphs.items()}
        caps={c:max(s.bit_count() for s in p) for c,p in packs.items()}
        print("word",word,"available",len(sites),"caps",list(caps.values()))
        if len(word)==6:
            union=maximum_union([packs[c] for c in range(2,7)])
            print("maximum covered by 2..6",union,"total at most",union+sum(caps[c] for c in range(7,11)))
