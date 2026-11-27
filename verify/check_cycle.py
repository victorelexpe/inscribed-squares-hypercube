"""Standalone check (standard library only, no imports from this repo).

Usage: python verify/check_cycle.py FILE.json [FILE.json ...]

A file holds either {"n": n, "cycle": [...]}, a Hamiltonian cycle, or
{"n": n, "cycles": [[...], ...]}, a 2-factor (disjoint cycles covering all
vertices). The script checks the structure, then checks square-freeness
in two independent ways:
  A. every 2-face of Q_n: at most one edge of each opposite pair is used;
  B. every pair of used edges: no two disjoint edges whose four endpoints
     span a 4-cycle (the literal definition).
"""

import itertools
import json
import sys


def require(cond, msg="check failed"):
    """Like assert, but not removed by `python -O`."""
    if not cond:
        sys.exit(f"FAILED: {msg}")


def hd(a, b):
    return bin(a ^ b).count("1")


def check(path):
    data = json.load(open(path))
    n = data["n"]
    N = 2 ** n
    cycles = [data["cycle"]] if "cycle" in data else data["cycles"]
    kind = "Hamiltonian cycle" if "cycle" in data else f"2-factor with {len(cycles)} cycles"
    print(f"{path}: n = {n}, {kind}")

    verts = [v for c in cycles for v in c]
    require(sorted(verts) == list(range(N)), "vertices are not covered exactly once")
    E = set()
    for c in cycles:
        require(len(c) >= 4, "a cycle needs at least 4 vertices")
        for i in range(len(c)):
            a, b = c[i], c[(i + 1) % len(c)]
            require(hd(a, b) == 1, "consecutive vertices are not adjacent")
            E.add(frozenset((a, b)))
    require(len(E) == N, "repeated edge")
    print(f"  OK: {N} vertices covered exactly once, {N} hypercube edges, every vertex of degree 2")

    faces = bad_a = 0
    for v in range(N):
        for i, j in itertools.combinations(range(n), 2):
            if v >> i & 1 or v >> j & 1:
                continue
            faces += 1
            a, b, c, d = v, v ^ (1 << i), v ^ (1 << i) ^ (1 << j), v ^ (1 << j)
            if frozenset((a, b)) in E and frozenset((d, c)) in E:
                bad_a += 1
            if frozenset((a, d)) in E and frozenset((b, c)) in E:
                bad_a += 1
    expected = 2 ** (n - 2) * n * (n - 1) // 2
    require(faces == expected)
    print(f"  Method A: {faces} faces checked, inscribed squares: {bad_a}")

    bad_b = 0
    for e1, e2 in itertools.combinations(E, 2):
        if e1 & e2:
            continue
        (a, b), (c, d) = tuple(e1), tuple(e2)
        if (hd(a, c) == 1 and hd(b, d) == 1) or (hd(a, d) == 1 and hd(b, c) == 1):
            bad_b += 1
    print(f"  Method B: {N * (N - 1) // 2} edge pairs checked, pairs spanning a 4-cycle: {bad_b}")

    ok = bad_a == bad_b == 0
    print("  VERDICT:", f"SQUARE-FREE {kind.upper()}" if ok else "NOT square-free")
    return ok


if __name__ == "__main__":
    results = [check(p) for p in sys.argv[1:]]
    sys.exit(0 if results and all(results) else 1)
