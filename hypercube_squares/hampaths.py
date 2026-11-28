"""
Square-free Hamiltonian PATHS of Q_n.

Encoding: add an apex vertex joined to every vertex of Q_n; a Hamiltonian path
of Q_n is a Hamiltonian cycle through the apex. Variables: one per edge of Q_n,
then one per apex edge, then auxiliary variables of a sequential counter.

  - every vertex of Q_n has degree exactly 2, counting its apex edge;
  - the apex has degree exactly 2 (exactly two path ends);
  - for every 2-face of Q_n, at most one edge of each opposite pair.

Solutions without connectivity are spanning subgraphs made of one path plus
disjoint cycles. If this formula is unsatisfiable there is no square-free
Hamiltonian path; that case can be certified with a DRAT proof (--certify).
Otherwise connectivity is added lazily (--solve), as in cnf.py.

No symmetry breaking is used unless --fix-start is given.

Usage:
    python -m hypercube_squares.hampaths --n 6 --certify
    python -m hypercube_squares.hampaths --n 7 --certify --binary-proof --seed 4   # ~71 min, 4 GB proof
    python -m hypercube_squares.hampaths --n 8 --solve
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

RESULTS_DIR = Path(__file__).resolve().parent.parent / "results"


class PathCNF:
    def __init__(self, n: int, fix_start: bool = False):
        self.n, self.N = n, 1 << n
        self.var: dict[tuple[int, int], int] = {}
        for low in range(self.N):
            for d in range(n):
                if not low >> d & 1:
                    self.var[low, d] = len(self.var) + 1
        self.apex = {v: len(self.var) + 1 + v for v in range(self.N)}
        self.top = len(self.var) + self.N
        self.clauses: list[list[int]] = []
        self._degree()
        self._apex_exactly_two()
        self._squares()
        if fix_start:
            self.clauses.append([self.apex[0]])

    def edge(self, u: int, v: int) -> int:
        diff = u ^ v
        return self.var[u & ~diff, diff.bit_length() - 1]

    def _degree(self):
        for v in range(self.N):
            inc = [self.edge(v, v ^ 1 << d) for d in range(self.n)] + [self.apex[v]]
            for S in itertools.combinations(inc, len(inc) - 1):   # at least 2
                self.clauses.append(list(S))
            for S in itertools.combinations(inc, 3):              # at most 2
                self.clauses.append([-x for x in S])

    def _new(self) -> int:
        self.top += 1
        return self.top

    def _apex_exactly_two(self):
        xs = [self.apex[v] for v in range(self.N)]
        # at least 2: no single apex edge is the only one chosen, and at least one is chosen
        self.clauses.append(list(xs))
        for i, x in enumerate(xs):
            self.clauses.append([-x] + [y for j, y in enumerate(xs) if j != i])
        # at most 2: sequential counter (Sinz 2005), s[i][j] = "at least j+1 of x_0..x_i"
        k = 2
        s = [[self._new() for _ in range(k)] for _ in range(len(xs))]
        for i, x in enumerate(xs):
            self.clauses.append([-x, s[i][0]])
            if i > 0:
                for j in range(k):
                    self.clauses.append([-s[i - 1][j], s[i][j]])
                for j in range(1, k):
                    self.clauses.append([-x, -s[i - 1][j - 1], s[i][j]])
                self.clauses.append([-x, -s[i - 1][k - 1]])

    def _squares(self):
        for v in range(self.N):
            for i, j in itertools.combinations(range(self.n), 2):
                if v >> i & 1 or v >> j & 1:
                    continue
                a, b, c, d = v, v ^ 1 << i, v ^ 1 << i ^ 1 << j, v ^ 1 << j
                self.clauses.append([-self.edge(a, b), -self.edge(d, c)])
                self.clauses.append([-self.edge(a, d), -self.edge(b, c)])

    def dimacs(self) -> str:
        return f"p cnf {self.top} {len(self.clauses)}\n" + "".join(
            " ".join(map(str, c)) + " 0\n" for c in self.clauses)

    # --- lazy connectivity
    def graph(self, model) -> dict[int, list[int]]:
        true = {x for x in model if x > 0}
        adj = {v: [] for v in range(self.N + 1)}  # vertex N is the apex
        for (low, d), x in self.var.items():
            if x in true:
                u, v = low, low | 1 << d
                adj[u].append(v); adj[v].append(u)
        for v, x in self.apex.items():
            if x in true:
                adj[v].append(self.N); adj[self.N].append(v)
        return adj

    def components(self, adj) -> list[list[int]]:
        seen, comps = set(), []
        for s in adj:
            if s in seen:
                continue
            comp, stack = [], [s]
            seen.add(s)
            while stack:
                u = stack.pop(); comp.append(u)
                for w in adj[u]:
                    if w not in seen:
                        seen.add(w); stack.append(w)
            comps.append(comp)
        return comps

    def cut_clause(self, S) -> list[int]:
        S = set(S)
        lits = [x for (low, d), x in self.var.items() if (low in S) != ((low | 1 << d) in S)]
        lits += [x for v, x in self.apex.items() if (v in S) != (self.N in S)]
        return lits


def solve(n: int, fix_start: bool):
    from pysat.solvers import Solver

    F = PathCNF(n, fix_start)
    t, cuts = time.time(), 0
    with Solver(name="cadical195", bootstrap_with=F.clauses) as s:
        while True:
            if not s.solve():
                return {"n": n, "status": "UNSAT", "cuts": cuts, "seconds": round(time.time() - t, 1)}
            adj = F.graph(s.get_model())
            comps = F.components(adj)
            if len(comps) == 1:
                a, prev, path = adj[F.N][0], F.N, []
                cur = a
                while cur != F.N:
                    path.append(cur)
                    nxt = [w for w in adj[cur] if w != prev]
                    prev, cur = cur, nxt[0]
                return {"n": n, "status": "SAT", "cuts": cuts, "seconds": round(time.time() - t, 1), "path": path}
            for S in comps:
                s.add_clause(F.cut_clause(S)); cuts += 1


def certify(n: int, fix_start: bool, seed: int | None = None, binary: bool = False):
    """Write the formula, get a DRAT proof from kissat and check it with drat-trim.

    For n = 7 use binary=True: the text proof would be several times larger
    than the 4 GB binary one. The Q7 certificate came from seed 4.
    """
    RESULTS_DIR.mkdir(exist_ok=True)
    stem = RESULTS_DIR / f"paths_Q{n}" if not fix_start else RESULTS_DIR / f"paths_Q{n}_fixstart"
    cnf, drat = stem.with_suffix(".cnf"), stem.with_suffix(".drat")
    cnf.write_text(PathCNF(n, fix_start).dimacs())
    print(f"{cnf.name}: SHA-256 {hashlib.sha256(cnf.read_bytes()).hexdigest()}")
    for tool in ("kissat", "drat-trim"):
        if not shutil.which(tool):
            raise SystemExit(f"{tool} not found on PATH")
    cmd = ["kissat", "-q"] + ([] if binary else ["--no-binary"])
    if seed is not None:
        cmd.append(f"--seed={seed}")
    t = time.time()
    r = subprocess.run(cmd + [str(cnf), str(drat)], capture_output=True, text=True)
    status = [line for line in r.stdout.splitlines() if line.startswith("s ")]
    print(f"kissat: {status} in {time.time() - t:.1f}s")
    mode = ["-i"] if binary else []
    r = subprocess.run(["drat-trim", str(cnf), str(drat), *mode, "-t", "400000"], capture_output=True, text=True)
    print("drat-trim:", [line for line in r.stdout.splitlines() if line.startswith("s ")])


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--n", type=int, required=True)
    p.add_argument("--fix-start", action="store_true", help="path starts at vertex 0 (vertex-transitivity)")
    p.add_argument("--seed", type=int, help="kissat seed (with --certify)")
    p.add_argument("--binary-proof", action="store_true", help="binary DRAT proof (with --certify)")
    g = p.add_mutually_exclusive_group(required=True)
    g.add_argument("--solve", action="store_true")
    g.add_argument("--certify", action="store_true")
    g.add_argument("--cnf", action="store_true", help="print the formula (DIMACS)")
    a = p.parse_args()
    if a.cnf:
        print(PathCNF(a.n, a.fix_start).dimacs(), end="")
    elif a.certify:
        certify(a.n, a.fix_start, a.seed, a.binary_proof)
    else:
        r = solve(a.n, a.fix_start)
        print(json.dumps({k: v for k, v in r.items() if k != "path"}))
        if r["status"] == "SAT":
            RESULTS_DIR.mkdir(exist_ok=True)
            out = RESULTS_DIR / f"square_free_path_Q{a.n}.json"
            out.write_text(json.dumps({"n": a.n, "path": r["path"]}))
            print(f"saved {out}")


if __name__ == "__main__":
    main()
