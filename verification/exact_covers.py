"""Finite nonsingleton-color decisions using per-color pack lists and exact cover."""
import argparse
import json
from pathlib import Path
from time import perf_counter
from packing_sets import members, max_clique, cliques_of_size, maximal_first, orbit
from verify_finite_table import check_grid


def solve_cover(masks, pool):
    by_column = [0] * pool.bit_length()
    for idx, row in enumerate(masks):
        for v in members(row):
            by_column[v] |= 1 << idx
    def search(open_columns, rows):
        if not open_columns:
            return []
        options = min((by_column[v] & rows for v in members(open_columns)), key=int.bit_count)
        for idx in members(options):
            new_rows = rows
            row = masks[idx]
            for v in members(row):
                new_rows &= ~by_column[v]
            tail = search(open_columns ^ row, new_rows)
            if tail is not None:
                return [idx] + tail
        return None
    return search(pool, (1 << len(masks)) - 1)


def test(q, k, budget):
    n=4*q
    full=(1<<n)-1
    if k>=2+q//2:
        raise ValueError("This exact-cover specialization uses no interchangeable singleton labels.")
    def distance(a,b):
        r,x=abs(a%4-b%4),abs(a//4-b//4)
        return min(r,4-r)+min(x,q-x)
    graphs={c:[sum(1<<b for b in range(n) if distance(a,b)>c) for a in range(n)] for c in range(2,k+1)}
    bounds={c:1+max_clique(g,g[0]) for c,g in graphs.items()}
    seen=set(); classes=passed=skipped=0
    for first in maximal_first(q,n-sum(bounds.values())):
        if first in seen:
            continue
        classes+=1;seen.update(orbit(first,q,full));free=full^first
        caps={c:max_clique(g,free) for c,g in graphs.items()}
        slack=sum(caps.values())-free.bit_count()
        if slack<0:continue
        passed+=1
        rows=[]; colors=[]
        for c,g in graphs.items():
            for length in range(max(0,caps[c]-slack),caps[c]+1):
                for mask in cliques_of_size(g,free,length):
                    rows.append(mask | (1<<(n+c))); colors.append(c)
                    if len(rows)>budget:break
                if len(rows)>budget:break
            if len(rows)>budget:break
        if len(rows)>budget:
            skipped+=1; continue
        result=solve_cover(rows,free | sum(1<<(n+c) for c in graphs))
        if result is not None:
            grid=[[1]*q for _ in range(4)]
            for idx in result:
                for v in members(rows[idx]&full):
                    grid[v%4][v//4]=colors[idx]
            check_grid(grid,q,k)
            return dict(q=q,k=k,status="SAT",grid=grid,classes=classes,passed=passed)
    return dict(q=q,k=k,status="incomplete" if skipped else "UNSAT",classes=classes,passed=passed,skipped=skipped)


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('q',type=int);ap.add_argument('k',type=int)
    ap.add_argument('--budget',type=int,default=200000)
    args=ap.parse_args(); t=perf_counter()
    result=test(args.q,args.k,args.budget)
    result['seconds']=round(perf_counter()-t,3)
    print(result,flush=True)
    Path(__file__).with_name(f'cover-{args.q}-{args.k}.json').write_text(json.dumps(result))
