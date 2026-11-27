"""Rebuild the 30-column ten-color obstruction. Requires g++ or clang++ and Python 3.10+.

Run: python certificate_30.py
Alternatively: python certificate_30.py --from-log q30-capacities.txt
The latter repeats the independent orbit-total and residual-cover checks.
"""
import argparse
from collections import Counter
from pathlib import Path
import shutil
import subprocess
import tempfile
from packing_sets import max_clique, cliques_of_size

Q = 30
FULL = (1 << (4*Q)) - 1
MASKS = (0, 1, 2, 4, 8, 5, 10)


def labeled_totals():
    # Transfer by last two masks and weight; no rotation or reflection quotient.
    def dominates(a, b, c):
        return (a | b | c | ((b << 1) & 15) | (b >> 3) | (b >> 1) | ((b & 1) << 3)) == 15
    choices = {(a,b): [c for c in MASKS if not b & c and dominates(a,b,c)]
               for a in MASKS for b in MASKS}
    total = Counter()
    for first in MASKS:
        for second in MASKS:
            if first & second:
                continue
            states = {(first, second, first.bit_count() + second.bit_count()): 1}
            for length in range(2,Q):
                new = Counter()
                for (a,b,size), count in states.items():
                    for c in choices[a,b]:
                        weight = size + c.bit_count()
                        if weight + 2*(Q-length-1) >= 49:
                            new[b,c,weight] += count
                states = new
            for (a,b,weight), count in states.items():
                if first in choices[a,b] and dominates(b,first,second):
                    total[weight] += count
    return total


def cover(domains):
    if not domains:
        return True
    groups = sorted(domains, key=len)
    for mask in groups[0]:
        trimmed = [[v for v in rest if not v & mask] for rest in groups[1:]]
        if all(trimmed) and cover(trimmed):
            return True
    return False


def run(text):
    classes = {}
    survivors = []
    for line in text.splitlines():
        parts = line.split()
        if not parts: continue
        if parts[0] == "class":
            weight,orbits,passed,labeled = map(int,parts[1:])
            classes[weight] = (orbits,passed,labeled)
        if parts[0] == "survivor":
            if int(parts[2]) != 120 or len(parts[3]) != Q:
                raise ValueError(line)
            survivors.append(int(parts[3][::-1],16))
    totals = labeled_totals()
    if set(classes) != set(range(49,61)) or any(totals[w] != data[2] for w,data in classes.items()):
        raise ValueError("A labeled orbit total differs from independent dynamic programming.")
    if sum(a for a,b,t in classes.values()) != 212414 or sum(b for a,b,t in classes.values()) != 19:
        raise ValueError("Unexpected orbit counts")
    if len(set(survivors)) != 19 or len(survivors) != 19:
        raise ValueError("Unexpected survivor count")
    def distance(a,b):
        dr = abs(a%4-b%4); dx = abs(a//4-b//4)
        return min(dr,4-dr) + min(dx,Q-dx)
    gs = {c: [sum(1<<b for b in range(4*Q) if distance(a,b)>c) for a in range(4*Q)]
          for c in range(2,11)}
    for first in survivors:
        free = FULL ^ first
        caps = {c: max_clique(g,free) for c,g in gs.items()}
        if sum(caps.values()) != free.bit_count():
            raise ValueError("Unexpected capacity slack on survivor")
        groups = [list(cliques_of_size(g,free,caps[c])) for c,g in gs.items()]
        if cover(groups):
            raise ValueError("Found ten-coloring on a capacity-saturated survivor")
    print("All twelve labeled size totals agree with an independent cyclic transfer.")
    print("212414 orbits, 19 survivors; all are saturated and all 19 exact covers fail.")
    print("Eleven colors are necessary at width 30.")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--from-log",type=Path)
    args = ap.parse_args()
    if args.from_log:
        run(args.from_log.read_text(encoding="utf-8-sig"))
    else:
        compiler = shutil.which("g++") or shutil.which("clang++")
        if not compiler: raise SystemExit("Install g++ or clang++, or use --from-log.")
        source = Path(__file__).with_name("q30.cpp")
        with tempfile.TemporaryDirectory() as tmp:
            prog = Path(tmp)/"capacity30.exe"
            subprocess.run([compiler,"-O3","-std=c++17",str(source),"-o",str(prog)],check=True)
            run(subprocess.run([str(prog)],check=True,stdout=subprocess.PIPE,text=True).stdout)
