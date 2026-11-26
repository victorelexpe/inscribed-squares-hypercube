"""
Construction T: lift a square-free Hamiltonian cycle of Q_n to one of Q_(n+1).

Given a square-free Hamiltonian cycle C of Q_n, pick two cycle edges ab and dc
met in the order  a b ... d c  with b ~ c. Remove ab and dc and add bc. The
result P is a Hamiltonian path of Q_n from d to a, and a, d are at distance 3
(if they were adjacent, ab and dc would be opposite sides of the face abcd,
which is a square of C). Let t = a XOR d. In Q_(n+1) = two copies of Q_n, put
P in copy 0 and P XOR t in copy 1 (a path from a to d), and join them by the
two crossing edges at a and d. This gives one Hamiltonian cycle, and by the
splitting lemma (docs/CONSTRUCTION.md) it is square-free iff

  (1) bc creates no square in P, and
  (2) P and P XOR t share no edge.

Usage:
    python lift.py counterexamples/Q8_square_free_hamiltonian_cycle.json --up-to 14
"""

from __future__ import annotations

import argparse
import json
import random
import time
from pathlib import Path

from verifier import count_inscribed_squares, is_hamiltonian_cycle


def edge_key(u: int, v: int) -> tuple[int, int]:
    return (u, v) if u < v else (v, u)


def try_lift(cycle: list[int], n: int, rng: random.Random | None = None, max_tries: int | None = None):
    """Return a square-free Hamiltonian cycle of Q_(n+1) by construction T, or None."""
    N = len(cycle)
    pos = {v: i for i, v in enumerate(cycle)}
    C = {edge_key(cycle[i], cycle[(i + 1) % N]) for i in range(N)}
    starts = list(range(N))
    if rng:
        rng.shuffle(starts)
    tries = 0
    for i in starts:
        a, b = cycle[i], cycle[(i + 1) % N]
        for e in range(n):
            c = b ^ (1 << e)
            if c == a:
                continue
            j = pos[c]
            d = cycle[(j - 1) % N]  # order ... d c ...
            if d in (a, b) or c == cycle[(i + 2) % N]:
                continue
            # (1) the new edge bc must not be opposite to an edge of P
            P = C - {edge_key(a, b), edge_key(d, c)}
            ok = True
            for f in range(n):
                if (1 << f) == (b ^ c):
                    continue
                if edge_key(b ^ (1 << f), c ^ (1 << f)) in P:
                    ok = False
                    break
            if not ok:
                continue
            P.add(edge_key(b, c))
            tries += 1
            if max_tries and tries > max_tries:
                return None
            t = a ^ d
            # (2) P and P XOR t edge-disjoint
            if any(edge_key(u ^ t, v ^ t) in P for u, v in P):
                continue
            # build the path d -> ... -> a  (cycle with ab, dc removed, bc added)
            path_bc = [cycle[(i + 1 + k) % N] for k in range((j - 1 - (i + 1)) % N + 1)]  # b .. d
            path_ca = [cycle[(j + k) % N] for k in range((i - j) % N + 1)]                  # c .. a
            path = path_bc[::-1] + path_ca  # d .. b, c .. a
            assert path[0] == d and path[-1] == a and len(path) == N
            hi = 1 << n
            new = path + [(v ^ t) | hi for v in path[::-1]]  # copy 1: from (d^t)=a to (a^t)=d, reversed so it starts at a
            # path in copy 1 must start next to path end a: reversed P XOR t goes a^t^... check endpoints
            if new[N] != (a | hi):
                new = path + [(v ^ t) | hi for v in path]
            return new, (a, b, c, d)
    return None


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("start", help="JSON file with a square-free Hamiltonian cycle")
    p.add_argument("--up-to", type=int, default=12)
    p.add_argument("--seed", type=int, default=0)
    p.add_argument("--save", action="store_true", help="save each lifted cycle to results/")
    a = p.parse_args()

    data = json.loads(Path(a.start).read_text())
    n, cyc = data["n"], data["cycle"]
    assert is_hamiltonian_cycle(cyc, n) and count_inscribed_squares(cyc, n) == 0
    rng = random.Random(a.seed)
    while n < a.up_to:
        t0 = time.time()
        res = try_lift(cyc, n, rng)
        if res is None:
            print(f"Q_{n} -> Q_{n + 1}: construction T fails for this cycle")
            return
        cyc, (av, bv, cv, dv) = res
        n += 1
        ok = is_hamiltonian_cycle(cyc, n) and count_inscribed_squares(cyc, n) == 0
        print(f"Q_{n}: square-free Hamiltonian cycle {'VERIFIED' if ok else 'FAILED'} "
              f"({time.time() - t0:.1f}s; rewire a={av} b={bv} c={cv} d={dv}, t={av ^ dv:b})", flush=True)
        assert ok
        if a.save:
            out = Path(__file__).resolve().parent / "results"
            out.mkdir(exist_ok=True)
            (out / f"lifted_Q{n}.json").write_text(json.dumps({"n": n, "cycle": cyc}))


if __name__ == "__main__":
    main()
