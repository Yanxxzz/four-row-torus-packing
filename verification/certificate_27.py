"""Verify the eleven-color grid at width 27 and exclude a ten-color one."""
import json
from pathlib import Path
from exact_covers import test
from verify_finite_table import check_grid

if __name__ == "__main__":
    rows = json.loads(Path(__file__).with_name("extra-grid.json").read_text(encoding="utf8"))
    grid = next(item["grid"] for item in rows if (item["q"], item["k"]) == (27, 11))
    check_grid(grid, 27, 11)
    result = test(27, 10, 15000)
    if (result["status"], result["classes"], result["passed"], result["skipped"]) != ("UNSAT",533,0,0):
        raise ValueError(result)
    print("Width 27: verified eleven-color grid and 533 candidate first classes.")
    print("No candidate has enough total capacity for ten colors.")
