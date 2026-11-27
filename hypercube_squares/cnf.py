"""
Pure-SAT (CNF) search for square-free Hamiltonian cycles of Q_n, with
lazy connectivity cuts and an optional DRAT certificate.

Encoding
--------
* One variable per hypercube edge.
* Every vertex has degree exactly 2 (a 2-factor: disjoint cycles covering Q_n).
* No inscribed square: for every 2-face, not both edges of an opposite pair.
* Symmetry breaking (default): vertex 0 uses edges {0,1} and {0,2}. Sound
  because square-freeness is invariant under the automorphisms of Q_n.
* Connectivity is added lazily. When the solver returns several cycles, for
  each cycle with vertex set S we add the cut clause "some edge between S and
  the rest is used". Every Hamiltonian cycle satisfies every such clause, so
  the final formula (base + cuts) is UNSAT  <=>  no square-free Hamiltonian
  cycle exists (given the symmetry argument).

Observation: for n <= 7 the base formula is already UNSAT, i.e. Q_n has
no square-free 2-factor at all (connectivity is not needed). For n = 8, 9,
10 square-free 2-factors exist, so from n = 8 on any proof must use that the
cycle is connected.

Certificate (``--certify``)
---------------------------
Writes the final CNF and the list of cut sets, runs kissat to get a DRAT
proof of UNSAT, and checks it with drat-trim if installed. Anyone can then
re-check: (1) the base clauses with ``--check``, (2) each cut clause is the
boundary of its recorded set, (3) the DRAT proof.

Usage:
    python -m hypercube_squares.cnf --n 6
    python -m hypercube_squares.cnf --n 7 --certify              # needs: brew install kissat
    python -m hypercube_squares.cnf --n 8 --depth 12 --shard 0/8 # cube-and-conquer via assumptions
"""

from __future__ import annotations

import argparse
import itertools
import json
import shutil
import subprocess
import time
from pathlib import Path

from .verifier import count_inscribed_squares, is_hamiltonian_cycle

RESULTS_DIR = Path(__file__).resolve().parent.parent / "results"


class HypercubeCNF:
    def __init__(self, n: int, symmetry: bool = True, squares: bool = True):
        self.n, self.N = n, 1 << n
        self.squares = squares
        self.var: dict[tuple[int, int], int] = {}  # (low, d) -> var
        for low in range(self.N):
            for d in range(n):
                if not low >> d & 1:
                    self.var[low, d] = len(self.var) + 1
        self.clauses: list[list[int]] = []
        self.cut_sets: list[list[int]] = []
        self._degree()
        if squares:
            self._no_squares()
        if symmetry:
            self.clauses += [[self.edge(0, 1)], [self.edge(0, 2)]]

    def edge(self, u: int, v: int) -> int:
        diff = u ^ v
        return self.var[u & ~diff, diff.bit_length() - 1]

    def incident(self, v: int) -> list[int]:
        return [self.edge(v, v ^ (1 << d)) for d in range(self.n)]

    def _degree(self):
        n = self.n
        for v in range(self.N):
            xs = self.incident(v)
            for j in range(n):  # at least 2: no n-1 of them all false
                self.clauses.append([x for i, x in enumerate(xs) if i != j])
            for a, b, c in itertools.combinations(xs, 3):  # at most 2
                self.clauses.append([-a, -b, -c])

    def _no_squares(self):
        n = self.n
        for low in range(self.N):
            for d in range(n):
                for e in range(d + 1, n):
                    if low >> d & 1 or low >> e & 1:
                        continue
                    self.clauses.append([-self.var[low, d], -self.var[low | 1 << e, d]])
                    self.clauses.append([-self.var[low, e], -self.var[low | 1 << d, e]])

    def cut_clause(self, S) -> list[int]:
        S = set(S)
        return sorted({self.edge(v, v ^ (1 << d)) for v in S for d in range(self.n) if v ^ (1 << d) not in S})

    def components(self, model) -> list[list[int]]:
        true = {lit for lit in model if lit > 0}
        nbrs = {v: [v ^ (1 << d) for d in range(self.n) if self.edge(v, v ^ (1 << d)) in true]
                for v in range(self.N)}
        seen, comps = set(), []
        for s in range(self.N):
            if s in seen:
                continue
            cyc, prev, cur = [], None, s
            while cur not in seen:
                seen.add(cur)
                cyc.append(cur)
                a, b = nbrs[cur]
                prev, cur = cur, (b if a == prev else a)
            comps.append(cyc)
        return comps

    def dimacs(self) -> str:
        cls = self.clauses + [self.cut_clause(S) for S in self.cut_sets]
        head = f"p cnf {len(self.var)} {len(cls)}\n"
        return head + "".join(" ".join(map(str, c)) + " 0\n" for c in cls)


def solve_lazy(cnf: HypercubeCNF, solver, assumptions=(), log=None, added=0):
    """Return ("UNSAT", None) or ("SAT", cycle). Adds cut clauses to ``cnf`` and ``solver``."""
    it = 0
    while True:
        it += 1
        if not solver.solve(assumptions=list(assumptions)):
            return "UNSAT", None
        comps = cnf.components(solver.get_model())
        if len(comps) == 1:
            cyc = comps[0]
            assert is_hamiltonian_cycle(cyc, cnf.n)
            assert not cnf.squares or count_inscribed_squares(cyc, cnf.n) == 0
            return "SAT", cyc
        for S in comps:
            S = sorted(S)
            cnf.cut_sets.append(S)
            solver.add_clause(cnf.cut_clause(S))
        if log and it % 50 == 0:
            log(f"  iteration {it}: {len(cnf.cut_sets)} cuts so far")


def certify(cnf: HypercubeCNF, tag: str) -> None:
    RESULTS_DIR.mkdir(exist_ok=True)
    cnf_path = RESULTS_DIR / f"{tag}.cnf"
    cuts_path = RESULTS_DIR / f"{tag}_cuts.json"
    proof_path = RESULTS_DIR / f"{tag}.drat"
    cnf_path.write_text(cnf.dimacs())
    cuts_path.write_text(json.dumps({"n": cnf.n, "cut_sets": cnf.cut_sets}))
    print(f"CNF: {cnf_path}  ({len(cnf.clauses)} base clauses + {len(cnf.cut_sets)} cuts)")
    kissat = shutil.which("kissat")
    if not kissat:
        print("kissat not found (brew install kissat). Run manually:")
        print(f"  kissat {cnf_path} {proof_path} --no-binary")
        return
    t = time.time()
    r = subprocess.run([kissat, "-q", str(cnf_path), str(proof_path), "--no-binary"])
    print(f"kissat exit code {r.returncode} ({'UNSAT' if r.returncode == 20 else 'not UNSAT!'}) "
          f"in {time.time() - t:.1f}s; proof: {proof_path} ({proof_path.stat().st_size / 1e6:.1f} MB)")
    checker = shutil.which("drat-trim")
    if checker and r.returncode == 20:
        out = subprocess.run([checker, str(cnf_path), str(proof_path)], capture_output=True, text=True).stdout
        print("drat-trim:", "VERIFIED" if "s VERIFIED" in out else "NOT verified\n" + out[-500:])
    elif r.returncode == 20:
        print(f"To check the proof: drat-trim {cnf_path} {proof_path}  (https://github.com/marijnheule/drat-trim)")


def check_certificate(n: int, cnf_path: Path, cuts_path: Path, symmetry: bool = True) -> bool:
    """Independent check that the CNF file is exactly base + boundary clauses of the recorded sets."""
    data = json.loads(cuts_path.read_text())
    ref = HypercubeCNF(n, symmetry=symmetry)
    for S in data["cut_sets"]:
        assert 0 < len(S) < ref.N, "cut set must be a nonempty proper subset"
        ref.cut_sets.append(S)
    ok = cnf_path.read_text() == ref.dimacs()
    print("CNF matches base encoding + boundary cuts:", ok)
    return ok


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--n", type=int, default=5)
    p.add_argument("--solver", default="cadical195", help="PySAT solver name")
    p.add_argument("--certify", action="store_true", help="write CNF + cuts, produce/check a DRAT proof")
    p.add_argument("--check", nargs=2, metavar=("CNF", "CUTS_JSON"), help="verify a written CNF against the encoding")
    p.add_argument("--depth", type=int, default=0, help="cube-and-conquer: fix the first DEPTH edges (as assumptions)")
    p.add_argument("--shard", default="0/1")
    p.add_argument("--no-symmetry", action="store_true",
                   help="drop the symmetry-breaking units: the certificate then needs no external argument")
    a = p.parse_args()

    if a.check:
        ok = check_certificate(a.n, Path(a.check[0]), Path(a.check[1]), symmetry=not a.no_symmetry)
        raise SystemExit(0 if ok else 1)

    from pysat.solvers import Solver

    t0 = time.time()
    if not a.depth:
        cnf = HypercubeCNF(a.n, symmetry=not a.no_symmetry)
        with Solver(name=a.solver, bootstrap_with=cnf.clauses) as s:
            status, cyc = solve_lazy(cnf, s, log=print)
        print(f"Q_{a.n}: {status} in {time.time() - t0:.1f}s ({len(cnf.cut_sets)} connectivity cuts)")
        if status == "UNSAT" and not cnf.cut_sets:
            print(f"  No cut was needed: Q_{a.n} has no square-free 2-FACTOR at all (stronger statement).")
        if status == "SAT":
            from .verifier import save_square_free
            print(f"*** COUNTEREXAMPLE, verified — saved to {save_square_free(cyc, a.n, 'cnf')} ***")
        elif a.certify:
            certify(cnf, f"cnf_Q{a.n}{'_nosym' if a.no_symmetry else ''}")
        return

    # cube-and-conquer with assumptions; cuts learned on one cube help the next
    from .cpsat import enumerate_prefixes

    i, k = map(int, a.shard.split("/"))
    prefixes = [pr for idx, pr in enumerate(enumerate_prefixes(a.n, a.depth)) if idx % k == i]
    RESULTS_DIR.mkdir(exist_ok=True)
    out = RESULTS_DIR / f"cnf_split_Q{a.n}_d{a.depth}.jsonl"
    done = set()
    if out.exists():
        done = {tuple(json.loads(l)["prefix"]) for l in out.read_text().splitlines()}
    todo = [pr for pr in prefixes if tuple(pr) not in done]
    print(f"Q_{a.n}: shard {i}/{k}: {len(prefixes)} cubes, {len(todo)} to do -> {out}")
    cnf = HypercubeCNF(a.n, symmetry=False)
    with Solver(name=a.solver, bootstrap_with=cnf.clauses) as s:
        for idx, pr in enumerate(todo, 1):
            t = time.time()
            assum = [cnf.edge(u, v) for u, v in zip(pr, pr[1:])]
            status, cyc = solve_lazy(cnf, s, assum)
            dt = time.time() - t
            with open(out, "a") as f:
                f.write(json.dumps({"prefix": pr, "status": status, "seconds": round(dt, 2)}) + "\n")
            print(f"[{idx}/{len(todo)}] {status} {dt:.1f}s  cuts={len(cnf.cut_sets)}", flush=True)
            if status == "SAT":
                from .verifier import save_square_free
                print(f"*** COUNTEREXAMPLE — saved to {save_square_free(cyc, a.n, 'cnf-split')} ***")
                return
    print(f"Shard done in {time.time() - t0:.0f}s")


if __name__ == "__main__":
    main()
