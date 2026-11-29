"""Independent finite-strip check using python-sat (CaDiCaL 1.9.5)."""
from itertools import combinations
from collections import deque
from pysat.solvers import Solver


def formula(left, right):
    width = left + 8 + right
    points = [(j, r) for j in range(width) for r in range(4)]
    domains = {v: range(1, 9 if left <= v[0] < left + 8 else 10) for v in points}
    def literal(v, i):
        return 9 * (4*v[0] + v[1]) + i
    clauses = []
    for v in points:
        choices = [literal(v, i) for i in domains[v]]
        clauses.append(choices)
        clauses.extend([-a, -b] for a, b in combinations(choices, 2))
        distances = {v: 0}
        queue = deque([v])
        while queue:
            x, r = queue.popleft()
            for w in ((x-1,r), (x+1,r), (x,(r-1)%4), (x,(r+1)%4)):
                if 0 <= w[0] < width and w not in distances:
                    distances[w] = distances[x,r] + 1
                    queue.append(w)
        for w, d in distances.items():
            if w >= v:
                continue
            clauses.extend([-literal(v,i), -literal(w,i)] for i in domains[v]
                           if i in domains[w] and d <= i)
    return clauses, domains, literal


def run(left, right):
    clauses, domains, literal = formula(left, right)
    with Solver(name='cadical195', bootstrap_with=clauses) as sat:
        count = 0
        while sat.solve():
            count += 1
            positive = set(sat.get_model())
            coloring = [next(i for i in choices if literal(v,i) in positive)
                        for v, choices in domains.items()]
            if left or right:
                return "SAT", ''.join(str(i) for i in coloring)
            sat.add_clause([-literal(v,i) for v,i in zip(domains,coloring)])
        return ("UNSAT", None) if left or right else ("models", count)

if __name__ == '__main__':
    for left, right, expected in ((0,0,'models'), (6,5,'SAT'), (6,6,'UNSAT')):
        status, value = run(left,right)
        if status != expected or (status == 'models' and value != 448):
            raise ValueError((left, right, status, value))
        print(f'Margins {left},{right}: {status} {value if value is not None else ""}'.strip(),
              flush=True)
