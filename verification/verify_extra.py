"""Check additional finite witnesses and the 21- and 22-column lower bounds."""
import json
from pathlib import Path
from enumerate_four import decision
from verify_finite_table import check_grid
from exact_covers import test

for item in json.loads(Path(__file__).with_name('extra-grid.json').read_text(encoding='utf8')):
    q, k = item['q'], item['k']
    check_grid(item['grid'], q, k)
    if q in (21, 22):
        count, counterexample = decision(q, k-1)
        if counterexample is not None or count != {21: 24, 22: 36}[q]:
            raise ValueError((q, k, count))
    elif q == 27:
        proof = test(27, 10, 15000)
        if (proof["status"],proof["classes"],proof["passed"],proof["skipped"]) != ("UNSAT",533,0,0):
            raise ValueError(proof)
    # At q=26 the unrestricted nine-color theorem rules out k=9.
    print(f'Checked {q} columns with {k} colors.')
