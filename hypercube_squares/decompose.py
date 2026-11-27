"""
Square-free Hamiltonian decompositions of Q_n (n even).

Q_n (n even) is the edge-disjoint union of n/2 Hamiltonian cycles. This
script searches for such a decomposition in which EVERY cycle is square-free.

Encoding: one Boolean per (edge, colour); every edge gets exactly one of the
k = n/2 colours; each colour class has degree 2 at every vertex and no
inscribed square; connectivity of each colour is added lazily (cut clauses,
as in cnf_search.py). Symmetry breaking (sound): at vertex 0, colour c uses
the edges in directions 2c and 2c+1 (relabel colours and coordinates).

Usage:
    python -m hypercube_squares.decompose --n 8 --time_limit 7200
"""

from __future__ import annotations

import argparse
import itertools
import json
import multiprocessing as mp
import queue
import time
from pathlib import Path

from .verifier import count_inscribed_squares, is_hamiltonian_cycle

RESULTS_DIR = Path(__file__).resolve().parent.parent / "results"


def build(n: int, squares: bool = True):
    N, k = 1 << n, n // 2
    edges = [(low, d) for low in range(N) for d in range(n) if not low >> d & 1]
    var = {}
    for e in edges:
        for c in range(k):
            var[e, c] = len(var) + 1

    def edge(u, v):
        x = u ^ v
        return (u & ~x, x.bit_length() - 1)

    cl = []
    for e in edges:  # exactly one colour per edge
        cl.append([var[e, c] for c in range(k)])
        cl += [[-var[e, a], -var[e, b]] for a, b in itertools.combinations(range(k), 2)]
    for c in range(k):
        for v in range(N):
            xs = [var[edge(v, v ^ (1 << d)), c] for d in range(n)]
            for j in range(n):  # at least 2
                cl.append([x for i, x in enumerate(xs) if i != j])
            cl += [[-a, -b, -c3] for a, b, c3 in itertools.combinations(xs, 3)]  # at most 2
        if squares:
            for low in range(N):
                for d in range(n):
                    for f in range(d + 1, n):
                        if low >> d & 1 or low >> f & 1:
                            continue
                        cl.append([-var[(low, d), c], -var[(low | 1 << f, d), c]])
                        cl.append([-var[(low, f), c], -var[(low | 1 << d, f), c]])
    for c in range(k):  # symmetry breaking at vertex 0
        cl.append([var[(0, 2 * c), c]])
        cl.append([var[(0, 2 * c + 1), c]])
    return var, edge, cl


def colour_cycles(n, var, edge, model):
    true = {l for l in model if l > 0}
    N, k = 1 << n, n // 2
    out = []
    for c in range(k):
        nb = {v: [v ^ (1 << d) for d in range(n) if var[edge(v, v ^ (1 << d)), c] in true] for v in range(N)}
        seen, comps = set(), []
        for s in range(N):
            if s in seen:
                continue
            cyc, prev, cur = [], None, s
            while cur not in seen:
                seen.add(cur)
                cyc.append(cur)
                a, b = nb[cur]
                prev, cur = cur, (b if a == prev else a)
            comps.append(cyc)
        out.append(comps)
    return out


def cut(n, var, edge, c, S):
    S = set(S)
    return sorted({var[edge(v, v ^ (1 << d)), c] for v in S for d in range(n) if v ^ (1 << d) not in S})


def _search(n, squares, q):
    from pysat.solvers import Solver

    var, edge, cl = build(n, squares)
    t = time.time()
    cuts = 0
    with Solver(name="cadical195", bootstrap_with=cl) as s:
        while True:
            if not s.solve():
                q.put({"status": "UNSAT", "cuts": cuts, "seconds": time.time() - t})
                return
            per_colour = colour_cycles(n, var, edge, s.get_model())
            if all(len(comps) == 1 for comps in per_colour):
                q.put({"status": "SAT", "cycles": [comps[0] for comps in per_colour],
                       "cuts": cuts, "seconds": time.time() - t})
                return
            for c, comps in enumerate(per_colour):
                if len(comps) > 1:
                    for S in comps:
                        s.add_clause(cut(n, var, edge, c, S))
                        cuts += 1


def search(n: int, time_limit: float, squares: bool = True) -> dict:
    q = mp.Queue()
    p = mp.Process(target=_search, args=(n, squares, q), daemon=True)
    p.start()
    try:
        out = q.get(timeout=time_limit)
    except queue.Empty:
        out = {"status": "TIMEOUT", "seconds": time_limit}
    if p.is_alive():
        p.terminate()
    p.join(5)
    return out


def check_decomposition(n: int, cycles) -> None:
    all_edges = []
    for cyc in cycles:
        assert is_hamiltonian_cycle(cyc, n)
        all_edges += [frozenset((cyc[i], cyc[(i + 1) % len(cyc)])) for i in range(len(cyc))]
    assert len(all_edges) == len(set(all_edges)) == n * (1 << n) // 2, "not a decomposition"


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--n", type=int, required=True)
    p.add_argument("--time_limit", type=float, default=7200)
    a = p.parse_args()
    assert a.n % 2 == 0, "n must be even"
    out = search(a.n, a.time_limit)
    print(f"Q_{a.n} square-free Hamiltonian decomposition: {out['status']} in {out['seconds']:.1f}s"
          + (f" ({out['cuts']} cuts)" if "cuts" in out else ""))
    if out["status"] == "SAT":
        check_decomposition(a.n, out["cycles"])
        assert all(count_inscribed_squares(c, a.n) == 0 for c in out["cycles"])
        RESULTS_DIR.mkdir(exist_ok=True)
        path = RESULTS_DIR / f"decomposition_Q{a.n}.json"
        path.write_text(json.dumps({"n": a.n, "cycles": out["cycles"]}))
        print(f"verified and saved to {path}")


if __name__ == "__main__":
    main()
