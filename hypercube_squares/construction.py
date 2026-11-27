"""
Lifting construction: from a base pair in Q_n to a base pair in Q_(n+3).

A base pair (C, D, W1, W2, W3) consists of two edge-disjoint square-free
Hamiltonian cycles C, D of Q_n and three pairwise vertex-disjoint 8-cycles
W = w0..w7 whose edges alternate: w0w1, w2w3, w4w5, w6w7 in C and the other
four in D. See docs/CONSTRUCTION.md (lifting theorem) for the proof.

Q_(n+3) is split into 8 copies of Q_n, one for each g in Q_3, visited along
the Gray cycle G = 0,1,3,2,6,7,5,4. Vertex (u, g) is the integer u | g << n.

C': copy G[k] holds C (k even) or D (k odd) minus the edge y_(k-1) y_k, with
y_k = W1[k+1]; consecutive copies are joined at y_k.
D': the same with the roles of C and D swapped, using z_k = W2[k].
New walks: copies of W3 in three different copies.

Usage:
    python -m hypercube_squares.construction data/base_pairs/Q8.json --up-to 17
"""

from __future__ import annotations

import argparse
import json
import time
from pathlib import Path

from .verifier import count_inscribed_squares, is_hamiltonian_cycle

GRAY3 = [0, 1, 3, 2, 6, 7, 5, 4]


def ek(u: int, v: int) -> tuple[int, int]:
    return (u, v) if u < v else (v, u)


def cycle_edges(cyc):
    return {ek(cyc[i], cyc[(i + 1) % len(cyc)]) for i in range(len(cyc))}


def path_without_edge(cyc: list[int], start: int, end: int) -> list[int]:
    """The Hamiltonian path from start to end obtained by deleting edge {start, end} from cyc."""
    N = len(cyc)
    pos = {v: i for i, v in enumerate(cyc)}
    i, j = pos[start], pos[end]
    if (i + 1) % N == j:      # cyc goes start -> end: walk backwards from start
        return [cyc[(i - k) % N] for k in range(N)]
    if (j + 1) % N == i:      # cyc goes end -> start: walk forwards from start
        return [cyc[(i + k) % N] for k in range(N)]
    raise ValueError("start and end are not consecutive on the cycle")


def snake(n: int, cycles_by_parity: tuple[list[int], list[int]], ends: list[int]) -> list[int]:
    """Hamiltonian cycle of Q_(n+3): copy GRAY3[k] holds cycles_by_parity[k % 2] minus
    the edge ends[k-1] ends[k], traversed from ends[k-1] to ends[k]."""
    out = []
    for k, g in enumerate(GRAY3):
        cyc = cycles_by_parity[k % 2]
        path = path_without_edge(cyc, ends[k - 1], ends[k])
        out += [u | (g << n) for u in path]
    return out


def lift(n: int, C, D, walks):
    W1, W2, W3 = walks
    y = [W1[(k + 1) % 8] for k in range(8)]   # y_(k-1) y_k = W1[k] W1[k+1]: in C iff k even
    z = [W2[k] for k in range(8)]              # z_(k-1) z_k = W2[k-1] W2[k]: in D iff k even
    C2 = snake(n, (C, D), y)
    D2 = snake(n, (D, C), z)
    new_walks = []
    for k in range(3):
        g = GRAY3[k]
        w = W3 if k % 2 == 0 else W3[1:] + W3[:1]  # in odd copies C' uses D: shift so even steps lie in C'
        new_walks.append([u | (g << n) for u in w])
    return n + 3, C2, D2, new_walks


def check_base_pair(n, C, D, walks) -> None:
    for cyc in (C, D):
        assert is_hamiltonian_cycle(cyc, n), "not Hamiltonian"
        assert count_inscribed_squares(cyc, n) == 0, "has an inscribed square"
    EC, ED = cycle_edges(C), cycle_edges(D)
    assert not EC & ED, "C and D share an edge"
    assert len(walks) == 3 and all(len(w) == 8 and len(set(w)) == 8 for w in walks)
    assert not (set(walks[0]) & set(walks[1]) or set(walks[0]) & set(walks[2]) or set(walks[1]) & set(walks[2]))
    for w in walks:
        for k in range(8):
            assert ek(w[k], w[(k + 1) % 8]) in (EC if k % 2 == 0 else ED), "walk does not alternate"


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("base", help="JSON base pair (from pair_search.py)")
    p.add_argument("--up-to", type=int, default=17)
    p.add_argument("--save", action="store_true")
    a = p.parse_args()
    d = json.loads(Path(a.base).read_text())
    n, C, D, walks = d["n"], d["C"], d["D"], d["walks"]
    check_base_pair(n, C, D, walks)
    print(f"Q_{n}: base pair OK")
    while n + 3 <= a.up_to:
        t = time.time()
        n, C, D, walks = lift(n, C, D, walks)
        check_base_pair(n, C, D, walks)
        print(f"Q_{n}: two edge-disjoint square-free Hamiltonian cycles + 3 alternating 8-cycles VERIFIED "
              f"({len(C)} vertices, {time.time() - t:.1f}s)", flush=True)
        if a.save:
            out = Path(__file__).resolve().parent.parent / "results"
            out.mkdir(exist_ok=True)
            (out / f"constructed_Q{n}.json").write_text(json.dumps({"n": n, "C": C, "D": D, "walks": walks}))


if __name__ == "__main__":
    main()
