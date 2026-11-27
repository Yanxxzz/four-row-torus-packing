"""Verify the four-row packing colorings by comparing same-label vertex pairs.

python strip_upper.py　　　　　     verifies the finite certificates
python strip_upper.py --show 55　   also outputs a coloring for circumference 55
Requires Python 3.10+ with the standard library.
"""
import argparse
import json
from pathlib import Path

DATA = json.loads(Path(__file__).with_name("strip_blocks.json").read_text(encoding="utf-8"))
DIGITS = "0123456789ABCDE"
P = DATA["padding"]


def rotate(grid, shift):
    return [row[shift:] + row[:shift] for row in grid]


def concatenate(a, b):
    return [u + v for u, v in zip(a, b)]


def validate(grid, maximum):
    if len(grid) != 4 or len({len(r) for r in grid}) != 1 or len(grid[0]) < 3:
        raise ValueError("Wrong torus dimensions.")
    q = len(grid[0])
    classes = {}
    for row, entries in enumerate(grid):
        for col, label in enumerate(entries):
            c = DIGITS.index(label)
            if not 1 <= c <= maximum:
                raise ValueError("Color outside claimed palette.")
            for s, j in classes.setdefault(c, []):
                dr, dc = abs(row-s), abs(col-j)
                if min(dr,4-dr) + min(dc,q-dc) <= c:
                    raise ValueError(f"Conflict at width {q}, color {c}, sites {(row,col),(s,j)}")
            classes[c].append((row,col))


def families():
    # A key is a physical seed width, a value is (base rows, padding phase, palette).
    result = {16:(P,0,9)}
    for text, data in DATA["seeds"].items():
        phase = data["phase"]
        prefix = [row[:9] for row in rotate(P,phase)]
        result[int(text)] = (concatenate(prefix,data["tail"]),phase,data["max"])
    return result


def bound_and_witness(q, catalog=None):
    if q < 3:
        raise ValueError("The circumference of a simple cycle must be at least three.")
    catalog = families() if catalog is None else catalog
    candidates = [(k,w,rows,phase) for w,(rows,phase,k) in catalog.items()
                  if q>=w and (q-w)%16==0]
    if str(q) in DATA["singles"]:
        grid=DATA["singles"][str(q)]
        candidates.append((max(DIGITS.index(c) for row in grid for c in row),q,grid,0))
    k,w,base,phase = min(candidates, key=lambda entry:(entry[0],entry[1]))
    padding = rotate(P,phase)
    return k, [row + extra*((q-w)//16) for row,extra in zip(base,padding)]


def verify():
    catalog = families()
    for text,grid in DATA["singles"].items():
        if len(grid[0])!=int(text): raise ValueError("Incorrect standalone width.")
        validate(grid,14)
    for w,(base,phase,k) in catalog.items():
        if w!=len(base[0]) or min(w,16)<=k:
            raise ValueError(f"Width does not support the gluing argument at {w}.")
        padding = rotate(P,phase)
        validate(base,k)
        validate(padding,9)
        validate(concatenate(base,padding),k)
        validate(concatenate(padding,padding),9)
    # A progression w+16t with base and double joins verified covers all t>=0.
    for start,step,limit in ((3,1,14),(20,1,12),(24,2,11),(28,1,11),(40,2,10)):
        last = max(max(catalog),start) + 16
        for q in range(start,last+1,step):
            k,grid = bound_and_witness(q,catalog)
            if k>limit: raise ValueError(f"Width {q} lacks the claimed cap {limit}.")
            validate(grid,k)
        # Check a gluable representative for each permitted residue (no standalone exception).
        for q in range(last+1,last+17):
            if (q-start)%step: continue
            if not any(w<=q and (q-w)%16==0 and k<=limit for w,(_,_,k) in catalog.items()):
                raise ValueError(f"Infinite residue class {q%16} remains uncovered.")
        print(f"PASS  q >= {start}, step {step}, at most {limit} colors")
    print(f"PASS  {len(catalog)} cyclic seed families, both seams and all small exceptions")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--show",type=int)
    args = parser.parse_args()
    verify()
    if args.show is not None:
        k, grid = bound_and_witness(args.show)
        print(f"4 x {args.show}, palette 1 through {k}")
        for row in grid: print(" ".join(str(DIGITS.index(c)) for c in row))
