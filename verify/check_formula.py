"""Standalone check that a certified DIMACS file is the formula F_n of the note
(standard library only), independently of hypercube_squares/cnf.py.

F_n: one variable per edge of Q_n;
  - every vertex has degree exactly 2 among its n edges;
  - for every 2-face, at most one edge of each opposite pair.
The file is accepted if it equals F_n under a bijection between its variables
and the edges of Q_n (here: edges enumerated by (lower endpoint, direction)).

Usage: python verify/check_formula.py 7 results/certificates/cnf_Q7_nosym.cnf
"""
import itertools
import sys


def my_formula(n):
    N = 1 << n
    edges = [(u, d) for u in range(N) for d in range(n) if not u >> d & 1]
    var = {e: i + 1 for i, e in enumerate(edges)}

    def x(u, v):
        d = (u ^ v).bit_length() - 1
        return var[(min(u, v), d)]

    clauses = set()
    for v in range(N):
        inc = [x(v, v ^ (1 << d)) for d in range(n)]
        # at least 2 true  <=>  every (n-1)-subset contains a true literal
        for S in itertools.combinations(inc, n - 1):
            clauses.add(frozenset(S))
        # at most 2 true  <=>  no three true
        for S in itertools.combinations(inc, 3):
            clauses.add(frozenset(-a for a in S))
    for v in range(N):
        for i, j in itertools.combinations(range(n), 2):
            if v >> i & 1 or v >> j & 1:
                continue
            a, b, c, d = v, v ^ 1 << i, v ^ 1 << i ^ 1 << j, v ^ 1 << j
            clauses.add(frozenset((-x(a, b), -x(d, c))))   # opposite pair in direction i
            clauses.add(frozenset((-x(a, d), -x(b, c))))   # opposite pair in direction j
    return len(var), clauses


def read_dimacs(path):
    nv = None
    clauses, cur = [], []
    for line in open(path):
        if line.startswith("c") or not line.strip():
            continue
        if line.startswith("p"):
            nv = int(line.split()[2])
            continue
        for tok in line.split():
            t = int(tok)
            if t == 0:
                clauses.append(frozenset(cur)); cur = []
            else:
                cur.append(t)
    return nv, clauses


if __name__ == "__main__":
    n, path = int(sys.argv[1]), sys.argv[2]
    nv, fc = read_dimacs(path)
    mv, mc = my_formula(n)
    ok = nv == mv and len(fc) == len(set(fc)) == len(mc) and set(fc) == mc
    print(f"Q{n}: file {len(fc)} clauses / {nv} vars, mine {len(mc)} / {mv} -> {'IDENTICAL' if ok else 'DIFFERENT'}")
    sys.exit(0 if ok else 1)
