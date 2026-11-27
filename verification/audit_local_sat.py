"""Independently check four local cores and eight terminal words with python-sat."""
import argparse
from collections import deque
from itertools import combinations
from pysat.solvers import Solver


CORE_STATUS = {"50a": True, "5285": True, "528285": False, "528141a": False}
TERMINAL = (
    "5a5a50a5a5a", "14a5a05a5a5", "14a5a05a528",
    "5a5a5285a5a5", "14a5a14a5a5a", "14a5a41a5a5a",
    "14a5a14a5a14", "14a5a41a5a14",
)
EXPECTED = {**CORE_STATUS, **dict.fromkeys(TERMINAL, False)}


def encode(word):
    width = len(word)
    masks = [int(h, 16) for h in word]
    if any(mask not in (0,1,2,4,5,8,10) for mask in masks):
        raise ValueError("Adjacent vertices of color one within a column")
    if any(a & b for a, b in zip(masks, masks[1:])):
        raise ValueError("Adjacent vertices of color one in successive columns")
    free = [(r, j) for j, h in enumerate(word) for r in range(4)
            if not int(h, 16) & (1 << r)]
    clauses = []
    for r, j in free:
        choices = [1 + 9*(4*j+r) + i for i in range(9)]
        clauses.append(choices)
        clauses.extend([-a, -b] for a, b in combinations(choices, 2))
    for r, j in free:
        d = {(r, j): 0}
        queue = deque(d)
        while queue:
            u, v = queue.popleft()
            for a, b in (((u+1)%4,v), ((u-1)%4,v), (u,v+1), (u,v-1)):
                if 0 <= b < width and (a,b) not in d:
                    d[a,b] = d[u,v]+1
                    queue.append((a,b))
        for a, b in free:
            if (a,b) <= (r,j):
                continue
            for c in range(max(2,d[a,b]),11):
                clauses.append([-(1+9*(4*j+r)+c-2), -(1+9*(4*b+a)+c-2)])
    return len(free), clauses


def solve(clauses):
    with Solver(name="cadical195", bootstrap_with=clauses) as sat:
        return sat.solve()


def possible(word):
    _, clauses = encode(word)
    return solve(clauses)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("words", nargs="*", help="optional subset of the twelve published words")
    parser.add_argument("--counts", action="store_true",
                        help="include vacancies, distinct variables and clauses of the original formula")
    args = parser.parse_args()
    for word in args.words or EXPECTED:
        if word not in EXPECTED:
            parser.error("Unknown word: " + word)
        vacant, clauses = encode(word)
        answer = solve(clauses)
        status = "SAT" if answer else "UNSAT"
        if args.counts:
            variables = {abs(lit) for clause in clauses for lit in clause}
            print(word, status, vacant, len(variables), len(clauses), flush=True)
        else:
            print(word, status, flush=True)
        if answer != EXPECTED[word]:
            raise ValueError(word)
