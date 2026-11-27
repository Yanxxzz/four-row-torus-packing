"""Finite, exact packing-color decisions for specific four-row tori.

Python 3.10+; standard library, with packing_sets.py in this directory.
The first color may be enlarged to a maximal independent set. For labels
at least the torus diameter, the remaining vertices are interchangeable
singletons. Admissible non-singleton classes are cliques in distance
compatibility graphs. Per-class clique bounds prune the exhaustive search.
"""
import argparse
import json
from collections import Counter, deque
from functools import lru_cache
from pathlib import Path
from time import perf_counter
from packing_sets import members, max_clique, maximal_first, orbit, cliques_of_size


def decision(q, k):
    size=4*q
    diameter=q//2+2
    vertices=range(size)
    full=(1<<size)-1
    singletons=max(0,k-diameter+1)
    colors=sorted(range(2,min(k,diameter-1)+1),key=lambda c:(c%2==0,c==2,c))
    def metric(a,b):
        i,j=abs(a%4-b%4),abs(a//4-b//4)
        return min(i,4-i)+min(j,q-j)
    graph={c:[sum(1<<b for b in vertices if metric(a,b)>c) for a in vertices]
           for c in colors}
    @lru_cache(maxsize=100000)
    def bound(free,c):
        return max_clique(graph[c],free)
    cap={c:1+bound(graph[c][0],c) for c in colors}
    threshold=size-sum(cap.values())-singletons
    examined=Counter()
    def cover(free,level):
        need=free.bit_count()-singletons
        if need<=0:
            return {diameter+j:1<<v for j,v in enumerate(members(free))}
        if level==len(colors):
            return None
        left=colors[level:]
        available=sum(cap[c] for c in left)
        limits={}
        for c in left:
            limits[c]=bound(free,c)
            available+=limits[c]-cap[c]
            if need>available:
                return None
        c=left[0]
        if len(left)==1:
            chosen=next(cliques_of_size(graph[c],free,need))
            result=cover(free^chosen,level+1)
            result[c]=chosen
            return result
        examined[level]+=1
        minimum=max(0,need-available+limits[c])
        for n in range(limits[c],minimum-1,-1):
            for choice in cliques_of_size(graph[c],free,n):
                result=cover(free^choice,level+1)
                if result is not None:
                    result[c]=choice
                    return result
        return None
    seen=set()
    orbits=0
    for first in maximal_first(q,threshold):
        if first in seen: continue
        orbits+=1
        seen.update(orbit(first,q,full))
        chosen=cover(full^first,0)
        if chosen is None: continue
        chosen[1]=first
        flat=[next(c for c,mask in chosen.items() if mask>>(4*j+r)&1)
              for r in range(4) for j in range(q)]
        grid=[flat[r*q:(r+1)*q] for r in range(4)]
        for c,mask in chosen.items():
            ids=list(members(mask))
            if any(metric(a,b)<=c for a in ids for b in ids if a!=b):
                raise AssertionError("invalid witness")
        return orbits, grid
    return orbits, None


if __name__=='__main__':
    arg=argparse.ArgumentParser(description=__doc__)
    arg.add_argument('cases',nargs='+',help='WIDTH:PALETTE')
    arg.add_argument('--out',type=Path)
    args=arg.parse_args()
    for case in args.cases:
        q,k=map(int,case.split(':'))
        t=perf_counter()
        orbits,matrix=decision(q,k)
        rec=dict(q=q,k=k,orbits=orbits,sat=matrix is not None,grid=matrix,seconds=round(perf_counter()-t,3))
        print(json.dumps(rec),flush=True)
        if args.out:
            with args.out.open('a',encoding='utf8') as f: f.write(json.dumps(rec)+'\n')
