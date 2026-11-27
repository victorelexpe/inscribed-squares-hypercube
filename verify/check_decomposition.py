"""Standalone check (standard library only) that a file {"n", "cycles"} is a
decomposition of Q_n into Hamiltonian cycles, each without an inscribed square.

Usage: python verify/check_decomposition.py FILE.json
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


d = json.load(open(sys.argv[1]))
n, cycles = d["n"], d["cycles"]
N = 2 ** n
used = []
for idx, cyc in enumerate(cycles):
    require(sorted(cyc) == list(range(N)), f"cycle {idx}: not Hamiltonian")
    require(all(hd(cyc[i], cyc[(i + 1) % N]) == 1 for i in range(N)), f"cycle {idx}: bad step")
    E = {frozenset((cyc[i], cyc[(i + 1) % N])) for i in range(N)}
    for v in range(N):
        for i, j in itertools.combinations(range(n), 2):
            if v >> i & 1 or v >> j & 1:
                continue
            a, b, c, e = v, v ^ (1 << i), v ^ (1 << i) ^ (1 << j), v ^ (1 << j)
            require(not (frozenset((a, b)) in E and frozenset((e, c)) in E), f"cycle {idx}: square")
            require(not (frozenset((a, e)) in E and frozenset((b, c)) in E), f"cycle {idx}: square")
    used += list(E)
    print(f"  cycle {idx}: Hamiltonian, square-free")
total = n * N // 2
require(len(used) == len(set(used)) == total, "cycles overlap or miss edges")
print(f"  the {len(cycles)} cycles are edge-disjoint and cover all {total} edges of Q_{n}")
print("  VERDICT: SQUARE-FREE HAMILTONIAN DECOMPOSITION")
