"""
Exact verifier for the inscribed-squares property of Hamiltonian cycles in Q_n.

Conjecture (Sagols & Morales-Luna, arXiv:1009.3304): every Hamiltonian cycle
of Q_n (n >= 2) contains the two *opposite* edges of some 4-cycle (2-face).

Conventions
-----------
* Vertices are the integers 0 .. 2^n - 1.
* A cycle is a list of length 2^n containing every vertex once, consecutive
  vertices (including last -> first) at Hamming distance 1.
* An edge of Q_n is identified by (low, d): its direction d and its endpoint
  with bit d cleared. Its integer key is ``low * n + d``.
* Edges (low, d) and (low ^ (1 << e), d), e != d, are opposite sides of the
  2-face spanned by directions d and e. A cycle containing both has an
  inscribed square.

All checks run in O(2^n * n) instead of the quadratic pairwise scan.
"""

from __future__ import annotations

from typing import Iterable, Optional, Tuple

Edge = Tuple[int, int]  # (low endpoint, direction)


def binary_reflected_gray_code(n: int) -> list[int]:
    """Standard binary reflected Gray code: a Hamiltonian cycle of Q_n (n >= 2)."""
    return [i ^ (i >> 1) for i in range(1 << n)]


def is_hamiltonian_cycle(cycle: list[int], n: int) -> bool:
    """True iff ``cycle`` is a Hamiltonian cycle of Q_n."""
    N = 1 << n
    if n < 2 or len(cycle) != N:
        return False
    seen = bytearray(N)
    for v in cycle:
        if not (0 <= v < N) or seen[v]:
            return False
        seen[v] = 1
    for i in range(N):
        if (cycle[i] ^ cycle[(i + 1) % N]).bit_count() != 1:
            return False
    return True


def edge_of(u: int, v: int) -> Edge:
    """(low, direction) representation of the hypercube edge {u, v}."""
    diff = u ^ v
    d = diff.bit_length() - 1
    return (u & ~diff, d)


def cycle_edges(cycle: list[int]) -> list[Edge]:
    N = len(cycle)
    return [edge_of(cycle[i], cycle[(i + 1) % N]) for i in range(N)]


def edge_membership(edges: Iterable[Edge], n: int) -> bytearray:
    """Bitmap indexed by edge key (low * n + d)."""
    mark = bytearray((1 << n) * n)
    for low, d in edges:
        mark[low * n + d] = 1
    return mark


def _require_cycle(cycle: list[int], n: int) -> None:
    if not is_hamiltonian_cycle(cycle, n):
        raise ValueError("Input is not a valid Hamiltonian cycle of Q_%d" % n)


def iter_inscribed_squares(cycle: list[int], n: int):
    """Yield every inscribed square once, as a pair of opposite cycle edges."""
    _require_cycle(cycle, n)
    edges = cycle_edges(cycle)
    mark = edge_membership(edges, n)
    for low, d in edges:
        for e in range(n):
            if e == d:
                continue
            other = low ^ (1 << e)
            # report each unordered pair once
            if other > low and mark[other * n + d]:
                yield (low, d), (other, d)


def find_inscribed_square(cycle: list[int], n: int) -> Optional[tuple[Edge, Edge]]:
    """Return a witness pair of opposite edges, or None if square-free."""
    return next(iter_inscribed_squares(cycle, n), None)


def has_inscribed_square(cycle: list[int], n: int) -> bool:
    return find_inscribed_square(cycle, n) is not None


def count_inscribed_squares(cycle: list[int], n: int) -> int:
    """Number of (unordered) pairs of opposite cycle edges."""
    return sum(1 for _ in iter_inscribed_squares(cycle, n))


def edges_per_dimension(cycle: list[int], n: int) -> list[int]:
    counts = [0] * n
    for _, d in cycle_edges(cycle):
        counts[d] += 1
    return counts


def square_to_vertices(sq: tuple[Edge, Edge]) -> tuple[int, int, int, int]:
    """The 4 vertices of the face, in cyclic order."""
    (a, d), (b, _) = sq
    return (a, a | (1 << d), b | (1 << d), b)


def save_square_free(cycle: list[int], n: int, source: str):
    """Re-verify a square-free cycle from scratch and save it to results/."""
    import json
    import time
    from pathlib import Path

    assert is_hamiltonian_cycle(cycle, n)
    assert count_inscribed_squares(cycle, n) == 0
    out = Path(__file__).resolve().parent.parent / "results"
    out.mkdir(exist_ok=True)
    path = out / f"square_free_Q{n}_{int(time.time())}.json"
    path.write_text(json.dumps({"n": n, "source": source, "cycle": cycle}))
    return path


if __name__ == "__main__":
    print("Binary reflected Gray codes:")
    for n in range(2, 9):
        cyc = binary_reflected_gray_code(n)
        assert is_hamiltonian_cycle(cyc, n)
        sq = find_inscribed_square(cyc, n)
        print(f"  Q_{n}: squares={count_inscribed_squares(cyc, n):4d}  "
              f"witness={square_to_vertices(sq) if sq else None}")
