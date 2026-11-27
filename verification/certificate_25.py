"""Check a literal eleven-color witness and exclude ten colors at q=25."""
import json
from pathlib import Path
from enumerate_four import decision
from verify_finite_table import check_grid

if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("width25-witness.json").read_text(encoding="utf8"))
    if (data["q"], data["k"]) != (25, 11):
        raise ValueError("Wrong witness metadata")
    check_grid(data["grid"], 25, 11)
    classes, counterexample = decision(25, 10)
    if counterexample is not None or classes != 447:
        raise ValueError((classes, counterexample))
    print("Width 25: eleven-color grid confirmed by vertex BFS.")
    print("All 447 candidate first-class orbits fail with ten colors.")
