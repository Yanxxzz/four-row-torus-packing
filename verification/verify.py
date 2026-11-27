"""Check the Python certificates. The nine-window and odd-width proofs also use C++17."""
from pathlib import Path
import json
import runpy

from blocks import check_torus
from calculator import bounds

root = Path(__file__).resolve().parent

if __name__ == "__main__":
    for name in ("verify_finite_table", "certificate_11", "certificate_23", "certificate_25",
                 "certificate_27", "verify_extra", "strip_upper", "blocks", "one_ten", "checkerboard"):
        runpy.run_path(str(root / (name + ".py")), run_name="__main__")
    from independent_ten import check_witnesses, verify_lower
    verify_lower()
    check_witnesses(root / "blocks.py")
    from certificate_30 import run as verify_thirty
    verify_thirty((root / "q30-capacities.txt").read_text(encoding="utf-8-sig"))
    for entry in root.glob("even-*.json"):
        grid = json.loads(entry.read_text(encoding="utf-8"))
        if grid["q"] % 16 == 0 or grid["q"] < 10 or grid["k"] != 10:
            raise ValueError("Incorrect 10-color exception metadata")
        check_torus(grid["grid"], 10)
    for q in range(3, 113):
        low, high, witness = bounds(q)
        if low != high:
            raise ValueError((q, low, high))
        if q % 2 and q >= 25 and high != 11:
            raise ValueError(("odd classification", q))
        if q == 30 and (low, high) != (11, 11):
            raise ValueError(("width 30", low, high))
        if q >= 32 and q % 2 == 0 and (low != high or high != (9 if q % 16 == 0 else 10)):
            raise ValueError(("even classification", q))
        check_torus(witness(), high)
    print("PASS")
