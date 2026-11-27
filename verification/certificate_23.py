"""Rebuild the complete obstruction to using 11 colors at width 23."""
from exact_covers import test


if __name__ == "__main__":
    result = test(23, 11, 15000)
    if (result["status"],result["classes"],result["passed"],result["skipped"]) != ("UNSAT",370,2,0):
        raise ValueError(result)
    print("Width 23: 370 first-class orbits, 2 survivors, 0 skipped.")
    print("Exact cover fails for both survivors. Eleven colors are impossible.")
