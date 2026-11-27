"""Standalone check of a base pair for Theorem S (standard library only).

Usage: python counterexamples/check_base_pair.py FILE.json

A base pair {"n", "C", "D", "walks"} must satisfy:
  - C and D are Hamiltonian cycles of Q_n with no inscribed square;
  - C and D have no edge in common;
  - "walks" holds three pairwise vertex-disjoint 8-cycles w0..w7 whose edges
    alternate: w0w1, w2w3, w4w5, w6w7 in C and the other four in D.
"""

import itertools
import json
import sys


def hd(a, b):
    return bin(a ^ b).count("1")


def edges(cyc):
    return {frozenset((cyc[i], cyc[(i + 1) % len(cyc)])) for i in range(len(cyc))}


def check_cycle(cyc, n, name):
    N = 2 ** n
    assert sorted(cyc) == list(range(N)), f"{name}: not a permutation of the vertices"
    assert all(hd(cyc[i], cyc[(i + 1) % N]) == 1 for i in range(N)), f"{name}: non-adjacent step"
    E = edges(cyc)
    for v in range(N):
        for i, j in itertools.combinations(range(n), 2):
            if v >> i & 1 or v >> j & 1:
                continue
            a, b, c, d = v, v ^ (1 << i), v ^ (1 << i) ^ (1 << j), v ^ (1 << j)
            assert not (frozenset((a, b)) in E and frozenset((d, c)) in E), f"{name}: inscribed square"
            assert not (frozenset((a, d)) in E and frozenset((b, c)) in E), f"{name}: inscribed square"
    print(f"  {name}: Hamiltonian cycle of Q_{n}, no inscribed square")
    return E


def main(path):
    d = json.load(open(path))
    n, C, D, walks = d["n"], d["C"], d["D"], d["walks"]
    print(f"{path}: n = {n}")
    EC, ED = check_cycle(C, n, "C"), check_cycle(D, n, "D")
    assert not EC & ED, "C and D share an edge"
    print("  C and D are edge-disjoint")
    assert len(walks) == 3
    for w in walks:
        assert len(w) == 8 and len(set(w)) == 8
        for k in range(8):
            e = frozenset((w[k], w[(k + 1) % 8]))
            assert hd(w[k], w[(k + 1) % 8]) == 1
            assert e in (EC if k % 2 == 0 else ED), "walk does not alternate C, D"
    for a, b in itertools.combinations(walks, 2):
        assert not set(a) & set(b), "walks are not vertex-disjoint"
    print("  three vertex-disjoint alternating 8-cycles")
    print("  VERDICT: VALID BASE PAIR")


if __name__ == "__main__":
    for p in sys.argv[1:]:
        main(p)
