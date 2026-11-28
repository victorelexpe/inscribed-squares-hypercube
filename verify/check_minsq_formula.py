"""Standalone check of a certified minimum-squares formula (standard library only),
independently of hypercube_squares/minsquares.py.

Claim certified: Q_n has no Hamiltonian cycle with at most K inscribed squares
(an inscribed square = an opposite pair of a 2-face with both edges in the cycle).

The file must equal G_{n,K} plus connectivity cuts, where G_{n,K} is:
  - variables 1..E: edges of Q_n by (lower endpoint, direction);
  - variables E+1..E+M: one per opposite pair, in the order: vertex v with bits
    i, j clear, then i < j, then the pair of direction-i edges, then the pair of
    direction-j edges; clause (-e1 -e2 p);
  - every vertex has degree exactly 2 (all (n-1)-subsets of its edges, and
    no three of them);
  - "at most K pair variables true": the sequential counter of Sinz (2005) with
    s(i, j) = E+M+1+i*K+j, clauses
      (-x0 s(0,0)), (-s(0,j)) for 1<=j<K,
      for i>=1: (-xi s(i,0)), (-s(i-1,0) s(i,0)),
                (-xi -s(i-1,j-1) s(i,j)), (-s(i-1,j) s(i,j)) for 1<=j<K,
                (-xi -s(i-1,K-1)).
  - each cut clause is exactly the set of edges with one end in S, for a
    recorded nonempty proper vertex set S (from the cuts file).

Soundness: a Hamiltonian cycle with at most K squares satisfies every clause
with p = "both edges chosen" and s(i,j) = "at least j+1 of p_0..p_i" (Sinz),
and it crosses every cut. So unsatisfiability gives minimum >= K+1.

Usage: python verify/check_minsq_formula.py results/minsq_Q5_le15.cnf results/minsq_Q5_le15_cuts.json
"""
import itertools
import json
import sys


def read_dimacs(path):
    nvars = nclauses = None
    clauses, cur = [], []
    with open(path) as f:
        for line in f:
            line = line.strip()
            if not line or line[0] == "c":
                continue
            if line[0] == "p":
                _, _, nvars, nclauses = line.split()
                nvars, nclauses = int(nvars), int(nclauses)
                continue
            for tok in line.split():
                lit = int(tok)
                if lit == 0:
                    clauses.append(frozenset(cur))
                    cur = []
                else:
                    cur.append(lit)
    if cur or nvars is None or len(clauses) != nclauses:
        raise SystemExit("malformed DIMACS file")
    return nvars, clauses


def expected(n, K):
    N = 1 << n
    edges = [(u, d) for u in range(N) for d in range(n) if not u >> d & 1]
    var = {e: i + 1 for i, e in enumerate(edges)}
    E = len(edges)

    def x(u, v):
        d = (u ^ v).bit_length() - 1
        return var[(min(u, v), d)]

    cls = []
    for v in range(N):
        inc = [x(v, v ^ (1 << d)) for d in range(n)]
        cls += [frozenset(S) for S in itertools.combinations(inc, n - 1)]
        cls += [frozenset(-a for a in S) for S in itertools.combinations(inc, 3)]
    pairs = []
    for v in range(N):
        for i, j in itertools.combinations(range(n), 2):
            if v >> i & 1 or v >> j & 1:
                continue
            a, b, c, d = v, v ^ 1 << i, v ^ 1 << i ^ 1 << j, v ^ 1 << j
            pairs.append((x(a, b), x(d, c)))
            pairs.append((x(a, d), x(b, c)))
    M = len(pairs)
    for t, (e1, e2) in enumerate(pairs):
        cls.append(frozenset((-e1, -e2, E + 1 + t)))
    p = [E + 1 + t for t in range(M)]

    def s(i, j):
        return E + M + 1 + i * K + j

    cls.append(frozenset((-p[0], s(0, 0))))
    cls += [frozenset((-s(0, j),)) for j in range(1, K)]
    for i in range(1, M):
        cls.append(frozenset((-p[i], s(i, 0))))
        cls.append(frozenset((-s(i - 1, 0), s(i, 0))))
        for j in range(1, K):
            cls.append(frozenset((-p[i], -s(i - 1, j - 1), s(i, j))))
            cls.append(frozenset((-s(i - 1, j), s(i, j))))
        cls.append(frozenset((-p[i], -s(i - 1, K - 1))))
    return E + M + M * K, cls, var


def main():
    if len(sys.argv) != 3:
        raise SystemExit(__doc__)
    cnf_path, cuts_path = sys.argv[1], sys.argv[2]
    with open(cuts_path) as f:
        meta = json.load(f)
    n, K, cut_sets = meta["n"], meta["K"], meta["cut_sets"]
    if not (isinstance(K, int) and K >= 1):
        raise SystemExit("K must be a positive integer")
    nvars, clauses = read_dimacs(cnf_path)
    top, base, var = expected(n, K)
    N = 1 << n

    cuts = []
    for S in cut_sets:
        S = set(S)
        if not S or len(S) >= N or not S <= set(range(N)):
            print(f"FAIL: cut set of size {len(S)} is not a nonempty proper vertex set")
            sys.exit(1)
        cuts.append(frozenset(v for (low, d), v in var.items() if (low in S) != ((low | 1 << d) in S)))

    want = base + cuts
    if nvars != top:
        print(f"FAIL: header has {nvars} variables, expected {top}")
        sys.exit(1)
    if sorted(map(sorted, clauses)) != sorted(map(sorted, want)):
        got, exp = set(clauses), set(want)
        print(f"FAIL: clause multisets differ ({len(got - exp)} unexpected, {len(exp - got)} missing)")
        sys.exit(1)
    print(f"OK: file = G_{{{n},{K}}} ({len(base)} clauses) + {len(cuts)} connectivity cuts. "
          f"If it is unsatisfiable, every Hamiltonian cycle of Q_{n} has at least {K + 1} inscribed squares.")


if __name__ == "__main__":
    main()
