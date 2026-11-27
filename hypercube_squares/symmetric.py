"""
Search for square-free Hamiltonian cycles of Q_n that are invariant under a
given automorphism of Q_n (a coordinate permutation followed by an XOR mask).

Imposing a symmetry shrinks the search space, and cycles with a common
symmetry across several n are the natural starting point for a general
construction (docs/CONSTRUCTION.md).

Symmetries (--aut):
  complement            v -> v XOR 11...1 (antipodal map)
  rotate                cyclic shift of the coordinates
  rotate+complement     both
  xor:MASK              v -> v XOR MASK (MASK in binary, e.g. xor:11)
  perm:P0,P1,...[:MASK] coordinate i -> P_i, then XOR MASK (binary)

Usage:
    python -m hypercube_squares.symmetric --n 8 --aut complement
    python -m hypercube_squares.symmetric --n 9 --aut complement --time_limit 3600
"""

from __future__ import annotations

import argparse
import json
import multiprocessing as mp
import queue
import time
from pathlib import Path

from .cnf import HypercubeCNF
from .verifier import count_inscribed_squares, is_hamiltonian_cycle

RESULTS_DIR = Path(__file__).resolve().parent.parent / "results"


def parse_automorphism(spec: str, n: int):
    """Return (perm, mask) for a --aut spec."""
    ident = list(range(n))
    ones = (1 << n) - 1
    rot = [(i + 1) % n for i in range(n)]
    if spec == "complement":
        return ident, ones
    if spec == "rotate":
        return rot, 0
    if spec == "rotate+complement":
        return rot, ones
    if spec.startswith("xor:"):
        return ident, int(spec[4:], 2)
    if spec.startswith("perm:"):
        parts = spec[5:].split(":")
        perm = [int(x) for x in parts[0].split(",")]
        mask = int(parts[1], 2) if len(parts) > 1 else 0
        if sorted(perm) != ident:
            raise ValueError("perm must be a permutation of 0..n-1")
        return perm, mask
    raise ValueError(f"unknown automorphism: {spec}")


def apply(perm, mask, v: int) -> int:
    w = 0
    for i, p in enumerate(perm):
        if v >> i & 1:
            w |= 1 << p
    return w ^ mask


def invariant_cnf(n: int, perm, mask, squares: bool = True) -> HypercubeCNF:
    """Square-free 2-factor CNF plus: the edge set is invariant under the automorphism."""
    cnf = HypercubeCNF(n, symmetry=False, squares=squares)
    for (low, d), var in list(cnf.var.items()):
        u, v = low, low | (1 << d)
        img = cnf.edge(apply(perm, mask, u), apply(perm, mask, v))
        if img != var:
            cnf.clauses += [[-var, img], [var, -img]]
    return cnf


def _search(n, perm, mask, squares, q):
    from pysat.solvers import Solver

    cnf = invariant_cnf(n, perm, mask, squares)
    t = time.time()
    with Solver(name="cadical195", bootstrap_with=cnf.clauses) as s:
        while True:
            if not s.solve():
                q.put({"status": "UNSAT", "cuts": len(cnf.cut_sets), "seconds": time.time() - t})
                return
            comps = cnf.components(s.get_model())
            if len(comps) == 1:
                q.put({"status": "SAT", "cycle": comps[0], "cuts": len(cnf.cut_sets), "seconds": time.time() - t})
                return
            for S in comps:
                S = sorted(S)
                cnf.cut_sets.append(S)
                s.add_clause(cnf.cut_clause(S))


def search(n: int, perm, mask, time_limit: float = 600, squares: bool = True) -> dict:
    """Run the search in a child process so the time limit is enforced."""
    q = mp.Queue()
    p = mp.Process(target=_search, args=(n, perm, mask, squares, q), daemon=True)
    p.start()
    try:
        out = q.get(timeout=time_limit)
    except queue.Empty:
        out = {"status": "TIMEOUT", "seconds": time_limit}
    if p.is_alive():
        p.terminate()
    p.join(5)
    return out


def describe(cycle: list[int], n: int, perm, mask) -> dict:
    """How the automorphism acts on the cycle (e.g. as a rotation by half)."""
    N = len(cycle)
    pos = {v: i for i, v in enumerate(cycle)}
    shifts = {(pos[apply(perm, mask, v)] - pos[v]) % N for v in cycle}
    rev = {(pos[apply(perm, mask, v)] + pos[v]) % N for v in cycle}
    seq = [(cycle[i] ^ cycle[(i + 1) % N]).bit_length() - 1 for i in range(N)]
    return {
        "acts_as_rotation_by": sorted(shifts)[0] if len(shifts) == 1 else None,
        "acts_as_reflection": len(rev) == 1,
        "edges_per_dimension": [seq.count(d) for d in range(n)],
    }


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--n", type=int, required=True)
    p.add_argument("--aut", default="complement")
    p.add_argument("--time_limit", type=float, default=600)
    a = p.parse_args()

    perm, mask = parse_automorphism(a.aut, a.n)
    print(f"Q_{a.n}, invariant under {a.aut} (perm={perm}, mask={mask:0{a.n}b}), limit {a.time_limit:.0f}s")
    out = search(a.n, perm, mask, a.time_limit)
    print(f"{out['status']} in {out['seconds']:.1f}s" + (f" ({out['cuts']} cuts)" if "cuts" in out else ""))
    if out["status"] == "SAT":
        cyc = out["cycle"]
        assert is_hamiltonian_cycle(cyc, a.n) and count_inscribed_squares(cyc, a.n) == 0
        info = describe(cyc, a.n, perm, mask)
        print(info)
        RESULTS_DIR.mkdir(exist_ok=True)
        path = RESULTS_DIR / f"symmetric_Q{a.n}_{a.aut.replace(':', '-').replace(',', '')}.json"
        path.write_text(json.dumps({"n": a.n, "automorphism": a.aut, "cycle": cyc, **info}))
        print(f"saved to {path}")


if __name__ == "__main__":
    main()
