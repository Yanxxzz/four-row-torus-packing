"""Verify that a ten-coloring of the infinite four-row cylinder cannot change phase.

Run with Python 3.10+ and g++ or clang++. The argument --binary may be used
with an already compiled odd_packing.cpp. All candidate sets are regenerated.
"""
import argparse
from itertools import product
from pathlib import Path
import shutil
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
MASKS = (0, 1, 2, 4, 8, 5, 10)
ROW_MAPS = [
    {m: sum(1 << ((offset + sign*r) % 4) for r in range(4) if m >> r & 1)
     for m in MASKS}
    for offset in range(4) for sign in (-1, 1)
]


def images(word):
    for transform in ROW_MAPS:
        image = tuple(transform[m] for m in word)
        yield image
        yield image[::-1]


def canonical(word):
    return min(images(word))


def dominated(left, mid, right):
    vertical = ((mid << 1) | (mid >> 3) | (mid >> 1) | (mid << 3)) & 15
    return (left | mid | right | vertical) == 15


def cores():
    result = set()
    for gap in range(1, 7):
        right = 5 if gap % 2 else 10
        for interior in product((0, 1, 2, 4, 8), repeat=gap-1):
            word = (5, *interior, right)
            if any(a & b for a,b in zip(word, word[1:])):
                continue
            if all(dominated(a,b,c) for a,b,c in zip(word, word[1:], word[2:])):
                result.add(canonical(word))
    return result


def extend(words):
    candidates = set()
    for w in words:
        for left in MASKS:
            if left & w[0] or not dominated(left, w[0], w[1]):
                continue
            for right in MASKS:
                if not (right & w[-1]) and dominated(w[-2], w[-1], right):
                    candidates.add(canonical((left, *w, right)))
    return candidates


def bits(word):
    return sum(m << (4*j) for j,m in enumerate(word))


def encoded(word):
    return "".join(format(m, "x") for m in word)


def filter_words(candidates, test):
    # Failure to cover the vacancies for a larger independent mask also
    # excludes every smaller mask in the same coordinates.
    rejected_images = set()
    survivors = set()
    calls = 0
    for word in sorted(candidates, key=lambda w: (-bits(w).bit_count(), w)):
        mask = bits(word)
        if any(mask & larger == mask for larger in rejected_images):
            continue
        calls += 1
        if test(word):
            survivors.add(word)
        else:
            rejected_images.update(bits(img) for img in images(word))
    return survivors, calls


def verify(executable):
    expected = {2: ((6,6),(16,9),(46,3),(11,0)),
                3: ((10,9),(21,12),(79,5),(15,0))}
    shapes = sorted(cores(), key=len)
    if [encoded(w) for w in shapes] != ["50a","5285","528285","528141a"]:
        raise ValueError("Unexpected list of phase-changing cores")
    proc = subprocess.Popen([str(executable)], stdin=subprocess.PIPE,
                            stdout=subprocess.PIPE, text=True)
    def test(w):
        proc.stdin.write(encoded(w) + "\n")
        proc.stdin.flush()
        answer = proc.stdout.readline().strip()
        if answer not in ("YES", "NO"):
            raise RuntimeError(f"Local checker failed at {encoded(w)}")
        return answer == "YES"
    try:
        for w in shapes:
            gap = len(w)-1
            can_cover = test(w)
            print(f"gap {gap}, core {encoded(w)}, feasible {can_cover}", flush=True)
            if can_cover != (gap in expected):
                raise ValueError("Unexpected core status")
            words = {w}
            for margin,(n,k) in enumerate(expected.get(gap,()),1):
                candidates = extend(words)
                words,calls = filter_words(candidates,test)
                print(f"  margin {margin}, candidates {len(candidates)}, "
                      f"survivors {len(words)}, direct tests {calls}", flush=True)
                if (len(candidates),len(words)) != (n,k):
                    raise ValueError("Unexpected layer")
                if margin == 4 and calls != {2:3,3:5}[gap]:
                    raise ValueError("Unexpected final antichain")
        print("PASS: no phase-changing gap survives.", flush=True)
    finally:
        proc.stdin.close()
        if proc.wait() != 0:
            raise RuntimeError("Local checker exited with an error")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path)
    args = parser.parse_args()
    if args.binary:
        verify(args.binary.resolve())
    else:
        compiler = shutil.which("g++") or shutil.which("clang++")
        if not compiler:
            raise SystemExit("Compilation requires g++ or clang++ with C++17 support.")
        with tempfile.TemporaryDirectory() as tmp:
            program = Path(tmp) / "odd-packing.exe"
            subprocess.run([compiler, "-std=c++17", "-O3", str(HERE/"odd_packing.cpp"),
                            "-o", str(program)], check=True)
            verify(program)
