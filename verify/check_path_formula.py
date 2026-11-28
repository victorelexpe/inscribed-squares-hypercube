"""Standalone soundness check for a certified Hamiltonian-path formula
(standard library only), independently of hypercube_squares/hampaths.py.

Interpretation of the variables (fixed by this checker, not read from the code):
  - variables 1..E are the edges of Q_n, enumerated by (lower endpoint, direction);
  - variables E+1..E+N are "vertex v is an end of the path", v = 0..N-1;
  - any larger variable is auxiliary.

Every square-free Hamiltonian path P of Q_n with ends a != b (more generally,
every square-free spanning subgraph made of one path a..b and disjoint cycles)
gives the assignment "edges of P true, ends a and b true, all else false". The script checks that
every clause of the file is satisfied by every such assignment, extended by some
values of the auxiliary variables:

  1. clauses without auxiliary variables must be among the following, which hold
     for every such subgraph:
       - every vertex has degree exactly 2 counting its end variable
         (edges plus "is an end");
       - for every 2-face, at most one edge of each opposite pair;
       - at least 2 vertices are ends;
       - with --fix-start, the unit clause "vertex 0 is an end";
  2. clauses with auxiliary variables may contain only end and auxiliary
     variables, and for every pair of ends {a, b} the clauses restricted to that
     choice must be satisfiable in the auxiliary variables (checked by a small
     DPLL solver).

Hence, if the file is unsatisfiable, Q_n has no square-free Hamiltonian path.
This is the direction the certificate needs; the script does not check that the
formula is exactly as strong as the definition.

Usage: python verify/check_path_formula.py 7 results/paths_Q7.cnf [--fix-start]
"""
import itertools
import sys


def read_dimacs(path):
    nvars = None
    clauses, cur = [], []
    with open(path) as f:
        for line in f:
            line = line.strip()
            if not line or line[0] == "c":
                continue
            if line[0] == "p":
                parts = line.split()
                nvars, nclauses = int(parts[2]), int(parts[3])
                continue
            for tok in line.split():
                lit = int(tok)
                if lit == 0:
                    clauses.append(tuple(cur))
                    cur = []
                else:
                    cur.append(lit)
    if cur:
        raise SystemExit("unterminated last clause")
    if nvars is None or len(clauses) != nclauses:
        raise SystemExit(f"header mismatch: header says {nclauses} clauses, file has {len(clauses)}")
    return nvars, clauses


def valid_plain_clauses(n, fix_start):
    N = 1 << n
    edges = [(u, d) for u in range(N) for d in range(n) if not u >> d & 1]
    var = {e: i + 1 for i, e in enumerate(edges)}
    E = len(edges)
    end = {v: E + 1 + v for v in range(N)}

    def x(u, v):
        d = (u ^ v).bit_length() - 1
        return var[(min(u, v), d)]

    ok = set()
    for v in range(N):
        inc = [x(v, v ^ (1 << d)) for d in range(n)] + [end[v]]
        for S in itertools.combinations(inc, len(inc) - 1):   # at least 2 of n+1
            ok.add(frozenset(S))
        for S in itertools.combinations(inc, 3):              # at most 2 of n+1
            ok.add(frozenset(-a for a in S))
    for v in range(N):
        for i, j in itertools.combinations(range(n), 2):
            if v >> i & 1 or v >> j & 1:
                continue
            a, b, c, d = v, v ^ 1 << i, v ^ 1 << i ^ 1 << j, v ^ 1 << j
            ok.add(frozenset((-x(a, b), -x(d, c))))
            ok.add(frozenset((-x(a, d), -x(b, c))))
    ends = [end[v] for v in range(N)]
    ok.add(frozenset(ends))                                    # at least 1 end
    for i, e in enumerate(ends):                               # at least 2 ends
        ok.add(frozenset([-e] + ends[:i] + ends[i + 1:]))
    if fix_start:
        ok.add(frozenset([end[0]]))
    return E, N, ok


def dpll(clauses):
    """Satisfiability of a list of clauses (tuples of ints). Returns True/False."""
    assign = {}

    def simplify(cls):
        out = []
        for c in cls:
            new, sat = [], False
            for l in c:
                v = assign.get(abs(l))
                if v is None:
                    new.append(l)
                elif v == (l > 0):
                    sat = True
                    break
            if sat:
                continue
            if not new:
                return None
            out.append(new)
        return out

    def solve(cls):
        while True:
            cls = simplify(cls)
            if cls is None:
                return False
            if not cls:
                return True
            units = [c[0] for c in cls if len(c) == 1]
            if not units:
                break
            for l in units:
                if assign.get(abs(l), l > 0) != (l > 0):
                    return False
                assign[abs(l)] = l > 0
        l = cls[0][0]
        saved = dict(assign)
        for val in (l > 0, not l > 0):
            assign[abs(l)] = val
            if solve(cls):
                return True
            assign.clear()
            assign.update(saved)
        return False

    return solve(list(clauses))


def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    fix_start = "--fix-start" in sys.argv
    if len(args) != 2:
        raise SystemExit(__doc__)
    n, path = int(args[0]), args[1]
    nvars, clauses = read_dimacs(path)
    E, N, ok = valid_plain_clauses(n, fix_start)
    first_aux = E + N + 1

    plain, aux = [], []
    for c in clauses:
        if any(abs(l) > nvars for l in c):
            raise SystemExit(f"clause {c} uses a variable above the header's {nvars}")
        (aux if any(abs(l) >= first_aux for l in c) else plain).append(c)

    bad = [c for c in plain if frozenset(c) not in ok]
    if bad:
        print(f"FAIL: {len(bad)} clauses without auxiliary variables are not valid constraints, e.g. {bad[0]}")
        sys.exit(1)
    for c in aux:
        if any(abs(l) <= E for l in c):
            print(f"FAIL: clause {c} mixes edge variables with auxiliary variables")
            sys.exit(1)

    pairs = [(a, b) for a, b in itertools.combinations(range(N), 2) if not fix_start or a == 0]
    for a, b in pairs:
        ends_true = {E + 1 + a, E + 1 + b}
        restricted = []
        for c in aux:
            lits, sat = [], False
            for l in c:
                v = abs(l)
                if v < first_aux:            # end variable: value is fixed by {a, b}
                    if (v in ends_true) == (l > 0):
                        sat = True
                        break
                else:
                    lits.append(l)
            if sat:
                continue
            if not lits:
                print(f"FAIL: ends {a}, {b} falsify clause {c}")
                sys.exit(1)
            restricted.append(tuple(lits))
        if not dpll(restricted):
            print(f"FAIL: ends {a}, {b}: auxiliary clauses unsatisfiable")
            sys.exit(1)

    print(f"OK: n={n}, {len(clauses)} clauses ({len(plain)} plain, all valid; {len(aux)} with "
          f"{nvars - first_aux + 1} auxiliary variables, satisfiable for all {len(pairs)} end pairs). "
          f"Every square-free Hamiltonian path satisfies the formula.")


if __name__ == "__main__":
    main()
