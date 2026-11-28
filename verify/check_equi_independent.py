"""Standalone check of an equi-independent set of Q_n (standard library only).

An equi-independent set is an independent set of Q_n with as many vertices of even
weight as of odd weight. The file gives one; its size is a lower bound for the
equi-independence number alpha_=(Q_n).

Usage: python verify/check_equi_independent.py data/equi_independent/Q6.json
"""
import json
import sys


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    d = json.load(open(sys.argv[1]))
    n, S = d["n"], d["set"]
    N = 1 << n
    if len(set(S)) != len(S) or not all(isinstance(v, int) and 0 <= v < N for v in S):
        print("FAIL: entries must be distinct vertices of Q_n")
        sys.exit(1)
    s = set(S)
    for v in S:
        for i in range(n):
            if v ^ (1 << i) in s:
                print(f"FAIL: {v} and {v ^ (1 << i)} are adjacent")
                sys.exit(1)
    even = sum(1 for v in S if bin(v).count("1") % 2 == 0)
    odd = len(S) - even
    if even != odd:
        print(f"FAIL: {even} even and {odd} odd vertices")
        sys.exit(1)
    print(f"OK: independent set of Q_{n} with {even} even and {odd} odd vertices, "
          f"so alpha_=(Q_{n}) >= {len(S)}.")


if __name__ == "__main__":
    main()
