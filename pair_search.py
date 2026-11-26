"""
Find a BASE PAIR for construction S (docs/CONSTRUCTION.md): two edge-disjoint
square-free Hamiltonian cycles C, D of Q_n with three pairwise vertex-disjoint
(C,D)-alternating 8-cycles.

C is given (any square-free Hamiltonian cycle). D is searched with SAT:
square-free, degree 2, no edge of C, connectivity by lazy cuts. Alternating
8-cycles are then enumerated from the pair; if fewer than three disjoint
ones exist, D is blocked and the search continues.

Usage:
    python pair_search.py counterexamples/Q8_square_free_hamiltonian_cycle.json --time_limit 3600
"""

from __future__ import annotations

import argparse
import json
import multiprocessing as mp
import queue
import time
from pathlib import Path

from cnf_search import HypercubeCNF
from verifier import count_inscribed_squares, is_hamiltonian_cycle

RESULTS_DIR = Path(__file__).resolve().parent / "results"


def ek(u: int, v: int) -> tuple[int, int]:
    return (u, v) if u < v else (v, u)


def cycle_edges(cyc: list[int]) -> set[tuple[int, int]]:
    return {ek(cyc[i], cyc[(i + 1) % len(cyc)]) for i in range(len(cyc))}


def alternating_8cycles(C: list[int], D: list[int], limit: int = 20000) -> list[list[int]]:
    """8-cycles w0..w7 with w0w1, w2w3, w4w5, w6w7 in C and the other four edges in D."""
    nbC, nbD = {}, {}
    for cyc, nb in ((C, nbC), (D, nbD)):
        for u, v in cycle_edges(cyc):
            nb.setdefault(u, []).append(v)
            nb.setdefault(v, []).append(u)
    out = []

    def dfs(w):
        if len(out) >= limit:
            return
        k = len(w) - 1
        for x in (nbC if k % 2 == 0 else nbD)[w[-1]]:
            if k == 7:
                if x == w[0]:
                    out.append(w[:])
            elif x not in w:
                w.append(x)
                dfs(w)
                w.pop()

    for s in range(len(C)):
        dfs([s])
    return out


def three_disjoint(walks: list[list[int]]):
    sets = [set(w) for w in walks]
    for i in range(len(walks)):
        for j in range(i + 1, len(walks)):
            if sets[i] & sets[j]:
                continue
            for k in range(j + 1, len(walks)):
                if not (sets[k] & sets[i]) and not (sets[k] & sets[j]):
                    return [walks[i], walks[j], walks[k]]
    return None


def _search(C, n, q):
    from pysat.solvers import Solver

    D = HypercubeCNF(n, symmetry=False)
    clauses = list(D.clauses) + [[-D.edge(u, v)] for u, v in cycle_edges(C)]
    t = time.time()
    rejected = 0
    with Solver(name="cadical195", bootstrap_with=clauses) as s:
        while True:
            if not s.solve():
                q.put({"status": "UNSAT", "rejected": rejected, "seconds": time.time() - t})
                return
            comps = D.components(s.get_model())
            if len(comps) > 1:
                for S in comps:
                    s.add_clause(D.cut_clause(S))
                continue
            Dcyc = comps[0]
            walks = three_disjoint(alternating_8cycles(C, Dcyc))
            if walks:
                q.put({"status": "SAT", "D": Dcyc, "walks": walks, "rejected": rejected,
                       "seconds": time.time() - t})
                return
            rejected += 1
            s.add_clause([-D.edge(u, v) for u, v in cycle_edges(Dcyc)])  # block this D


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("cycle", help="JSON file with a square-free Hamiltonian cycle C")
    p.add_argument("--time_limit", type=float, default=3600)
    a = p.parse_args()
    data = json.loads(Path(a.cycle).read_text())
    n, C = data["n"], data["cycle"]
    q = mp.Queue()
    proc = mp.Process(target=_search, args=(C, n, q), daemon=True)
    proc.start()
    try:
        out = q.get(timeout=a.time_limit)
    except queue.Empty:
        out = {"status": "TIMEOUT", "seconds": a.time_limit}
    if proc.is_alive():
        proc.terminate()
    print(f"Q_{n} base pair: {out['status']} in {out['seconds']:.1f}s"
          + (f" ({out['rejected']} D cycles without 3 disjoint alternating 8-cycles)" if "rejected" in out else ""))
    if out["status"] == "SAT":
        D = out["D"]
        assert is_hamiltonian_cycle(D, n) and count_inscribed_squares(D, n) == 0
        assert not cycle_edges(C) & cycle_edges(D)
        RESULTS_DIR.mkdir(exist_ok=True)
        path = RESULTS_DIR / f"base_pair_Q{n}.json"
        path.write_text(json.dumps({"n": n, "C": C, "D": D, "walks": out["walks"]}))
        print(f"saved to {path}")


if __name__ == "__main__":
    main()
