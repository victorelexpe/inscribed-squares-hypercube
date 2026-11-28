"""
Minimum number of inscribed squares over the Hamiltonian cycles of Q_n (SAT).

Formula G_{n,K} (no symmetry breaking):
  * variables 1..E: the edges of Q_n, enumerated by (lower endpoint, direction);
  * variables E+1..E+M: one per opposite pair of a 2-face, enumerated by
    vertex v (with bits i, j clear), then i < j, then the pair in direction i
    before the pair in direction j; clause  (not e1) or (not e2) or p,
    so p is true whenever both edges of the pair are chosen;
  * every vertex has degree exactly 2;
  * at most K of the pair variables are true: sequential counter of Sinz (2005),
    auxiliary variables s[i][j] = E+M+1+i*K+j, "at least j+1 of p_0..p_i";
  * connectivity cuts, added lazily: for a cycle of a non-Hamiltonian solution
    with vertex set S, "some edge between S and the rest is chosen".

Every Hamiltonian cycle with at most K inscribed squares satisfies G_{n,K}
(with p = "both edges chosen" and the counter set to the true partial counts),
so if G_{n,K} is unsatisfiable the minimum is at least K+1.

Usage:
    python -m hypercube_squares.minsquares --n 5 --minimize --start 16
    python -m hypercube_squares.minsquares --n 5 --certify 15
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import shutil
import subprocess
import time
from pathlib import Path

from .verifier import count_inscribed_squares, is_hamiltonian_cycle

RESULTS_DIR = Path(__file__).resolve().parent.parent / "results"


class MinSquaresCNF:
    def __init__(self, n: int, K: int):
        if K < 1:
            raise ValueError("K must be at least 1")
        self.n, self.N, self.K = n, 1 << n, K
        self.var: dict[tuple[int, int], int] = {}
        for low in range(self.N):
            for d in range(n):
                if not low >> d & 1:
                    self.var[low, d] = len(self.var) + 1
        self.E = len(self.var)
        self.pairs: list[tuple[int, int]] = []   # (edge var, edge var) per pair variable
        for v in range(self.N):
            for i, j in itertools.combinations(range(n), 2):
                if v >> i & 1 or v >> j & 1:
                    continue
                a, b, c, d = v, v ^ 1 << i, v ^ 1 << i ^ 1 << j, v ^ 1 << j
                self.pairs.append((self.edge(a, b), self.edge(d, c)))   # direction-i edges
                self.pairs.append((self.edge(a, d), self.edge(b, c)))   # direction-j edges
        self.M = len(self.pairs)
        self.top = self.E + self.M + self.M * K
        self.clauses: list[list[int]] = []
        self.cut_sets: list[list[int]] = []
        for v in range(self.N):
            inc = [self.edge(v, v ^ 1 << d) for d in range(n)]
            self.clauses += [list(S) for S in itertools.combinations(inc, n - 1)]
            self.clauses += [[-x for x in S] for S in itertools.combinations(inc, 3)]
        for t, (e1, e2) in enumerate(self.pairs):
            self.clauses.append([-e1, -e2, self.E + 1 + t])
        self._at_most_k()

    def edge(self, u: int, v: int) -> int:
        diff = u ^ v
        return self.var[u & ~diff, diff.bit_length() - 1]

    def _at_most_k(self):
        K, x = self.K, [self.E + 1 + t for t in range(self.M)]
        s = lambda i, j: self.E + self.M + 1 + i * K + j  # noqa: E731
        self.clauses.append([-x[0], s(0, 0)])
        self.clauses += [[-s(0, j)] for j in range(1, K)]
        for i in range(1, self.M):
            self.clauses.append([-x[i], s(i, 0)])
            self.clauses.append([-s(i - 1, 0), s(i, 0)])
            for j in range(1, K):
                self.clauses.append([-x[i], -s(i - 1, j - 1), s(i, j)])
                self.clauses.append([-s(i - 1, j), s(i, j)])
            self.clauses.append([-x[i], -s(i - 1, K - 1)])

    def cut_clause(self, S) -> list[int]:
        S = set(S)
        return [x for (low, d), x in self.var.items() if (low in S) != ((low | 1 << d) in S)]

    def add_cut(self, S):
        self.cut_sets.append(sorted(S))
        self.clauses.append(self.cut_clause(S))
        return self.clauses[-1]

    def cycles(self, model) -> list[list[int]]:
        true = {x for x in model if 0 < x <= self.E}
        adj = {v: [] for v in range(self.N)}
        for (low, d), x in self.var.items():
            if x in true:
                adj[low].append(low | 1 << d)
                adj[low | 1 << d].append(low)
        seen, out = set(), []
        for s in range(self.N):
            if s in seen:
                continue
            cyc, prev, cur = [s], None, s
            seen.add(s)
            while True:
                nxt = [w for w in adj[cur] if w != prev][0] if prev is not None else adj[cur][0]
                if nxt == s:
                    break
                cyc.append(nxt); seen.add(nxt)
                prev, cur = cur, nxt
            out.append(cyc)
        return out

    def dimacs(self) -> str:
        return f"p cnf {self.top} {len(self.clauses)}\n" + "".join(
            " ".join(map(str, c)) + " 0\n" for c in self.clauses)


def solve(n: int, K: int, log=print):
    """Lazy-cut search. Returns (status, cycle or None, formula)."""
    from pysat.solvers import Solver

    F = MinSquaresCNF(n, K)
    with Solver(name="cadical195", bootstrap_with=F.clauses) as s:
        while True:
            if not s.solve():
                return "UNSAT", None, F
            cyc = F.cycles(s.get_model())
            if len(cyc) == 1:
                return "SAT", cyc[0], F
            for S in cyc:
                s.add_clause(F.add_cut(S))
            log(f"  K={K}: {len(F.cut_sets)} cuts")


def minimize(n: int, start: int, log=print):
    """Find Hamiltonian cycles with fewer and fewer squares, from K = start - 1 down."""
    best, K = None, start - 1
    while K >= 1:
        t = time.time()
        status, cyc, F = solve(n, K, log)
        log(f"K={K}: {status} in {time.time() - t:.1f}s, {len(F.cut_sets)} cuts")
        if status == "UNSAT":
            return best, K + 1, F
        if not is_hamiltonian_cycle(cyc, n):
            raise RuntimeError("solver returned a non-Hamiltonian cycle")
        c = count_inscribed_squares(cyc, n)
        best = cyc
        RESULTS_DIR.mkdir(exist_ok=True)
        (RESULTS_DIR / f"minsq_Q{n}_{c}.json").write_text(json.dumps({"n": n, "squares": c, "cycle": cyc}))
        log(f"  found a Hamiltonian cycle with {c} squares")
        K = c - 1
    return best, 1, None


def certify(n: int, K: int, binary: bool = False):
    """Prove G_{n,K} (with the cuts it needs) unsatisfiable and write CNF, cuts and DRAT proof."""
    status, _, F = solve(n, K)
    if status != "UNSAT":
        raise SystemExit(f"G_{n},{K} is satisfiable: there is a Hamiltonian cycle with <= {K} squares")
    RESULTS_DIR.mkdir(exist_ok=True)
    stem = RESULTS_DIR / f"minsq_Q{n}_le{K}"
    cnf, cuts, drat = stem.with_suffix(".cnf"), Path(f"{stem}_cuts.json"), stem.with_suffix(".drat")
    cnf.write_text(F.dimacs())
    cuts.write_text(json.dumps({"n": n, "K": K, "cut_sets": F.cut_sets}))
    print(f"{cnf.name}: {len(F.clauses)} clauses ({len(F.cut_sets)} cuts), "
          f"SHA-256 {hashlib.sha256(cnf.read_bytes()).hexdigest()}")
    print(f"{cuts.name}: SHA-256 {hashlib.sha256(cuts.read_bytes()).hexdigest()}")
    for tool in ("kissat", "drat-trim"):
        if not shutil.which(tool):
            raise SystemExit(f"{tool} not found on PATH")
    t = time.time()
    r = subprocess.run(["kissat", "-q"] + ([] if binary else ["--no-binary"]) + [str(cnf), str(drat)],
                       capture_output=True, text=True)
    print(f"kissat: {[l for l in r.stdout.splitlines() if l.startswith('s ')]} in {time.time() - t:.1f}s")
    r = subprocess.run(["drat-trim", str(cnf), str(drat), *(["-i"] if binary else []), "-t", "400000"],
                       capture_output=True, text=True)
    print("drat-trim:", [l for l in r.stdout.splitlines() if l.startswith("s ")])


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--n", type=int, required=True)
    p.add_argument("--binary-proof", action="store_true")
    g = p.add_mutually_exclusive_group(required=True)
    g.add_argument("--minimize", action="store_true", help="search downwards from --start")
    g.add_argument("--certify", type=int, metavar="K", help="certify: no Hamiltonian cycle with <= K squares")
    g.add_argument("--cnf", type=int, metavar="K", help="print G_{n,K} without cuts")
    p.add_argument("--start", type=int, help="known number of squares of some Hamiltonian cycle")
    a = p.parse_args()
    if a.cnf is not None:
        print(MinSquaresCNF(a.n, a.cnf).dimacs(), end="")
    elif a.certify is not None:
        certify(a.n, a.certify, a.binary_proof)
    else:
        if a.start is None:
            raise SystemExit("--minimize needs --start")
        best, low, _ = minimize(a.n, a.start)
        print(f"minimum for n={a.n}: {low}" + ("" if best else f" (no cycle below {a.start} found)"))


if __name__ == "__main__":
    main()
