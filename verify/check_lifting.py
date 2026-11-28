"""Standalone check of the lifting theorem as stated in the note (standard library only).

Written from the text of the note, independently of hypercube_squares/construction.py.
Checks a base pair, applies the construction of Theorem 2 repeatedly, and re-checks
every lifted base pair (Hamiltonicity, square-freeness, edge-disjointness and the two
alternating 8-cycles).

Usage: python verify/check_lifting.py data/base_pairs/Q8.json 20
"""
import json
import sys

GRAY = [0, 1, 3, 2, 6, 7, 5, 4]


def fail(msg):
    sys.exit("FAIL: " + msg)


def edge(a, b):
    return (a, b) if a < b else (b, a)


def edge_set(cyc):
    return {edge(cyc[i], cyc[(i + 1) % len(cyc)]) for i in range(len(cyc))}


def check_ham(cyc, n, name):
    N = 1 << n
    if len(cyc) != N or len(set(cyc)) != N or min(cyc) != 0 or max(cyc) != N - 1:
        fail(f"{name}: not a permutation of V(Q_{n})")
    for i in range(N):
        x = cyc[i] ^ cyc[(i + 1) % N]
        if x == 0 or x & (x - 1):
            fail(f"{name}: step {i} is not an edge")


def check_square_free(E, n, name):
    # different method from the repo: for every cycle edge (u, u^ei) and every
    # other direction j, the parallel edge (u^ej, u^ej^ei) must not be in E
    for (a, b) in E:
        ei = a ^ b
        for j in range(n):
            ej = 1 << j
            if ej == ei:
                continue
            if edge(a ^ ej, b ^ ej) in E:
                fail(f"{name}: inscribed square at edge {a}-{b}, direction {j}")


def check_base_pair(n, C, D, walks, name):
    check_ham(C, n, name + ".C")
    check_ham(D, n, name + ".D")
    EC, ED = edge_set(C), edge_set(D)
    if EC & ED:
        fail(name + ": C and D share an edge")
    check_square_free(EC, n, name + ".C")
    check_square_free(ED, n, name + ".D")
    if len(walks) != 2:
        fail(name + ": need two 8-cycles")
    seen = set()
    for t, w in enumerate(walks):
        if len(w) != 8 or len(set(w)) != 8:
            fail(f"{name}: W{t+1} is not an 8-cycle")
        if seen & set(w):
            fail(f"{name}: W{t+1} not vertex-disjoint from the others")
        seen |= set(w)
        for k in range(8):
            e = edge(w[k], w[(k + 1) % 8])
            if k % 2 == 0 and e not in EC:
                fail(f"{name}: W{t+1} edge {k} should be in C")
            if k % 2 == 1 and e not in ED:
                fail(f"{name}: W{t+1} edge {k} should be in D")
    return EC, ED


def path_without_edge(cyc, start, end):
    """Hamiltonian path of the cycle from start to end, where start-end is a cycle edge."""
    N = len(cyc)
    i = cyc.index(start)
    if cyc[(i + 1) % N] == end:      # walk backwards
        path = [cyc[(i - t) % N] for t in range(N)]
    elif cyc[(i - 1) % N] == end:    # walk forwards
        path = [cyc[(i + t) % N] for t in range(N)]
    else:
        fail("removed edge is not a cycle edge")
    if path[-1] != end:
        fail("path does not end at the other endpoint")
    return path


def glue(n, even_cycle, odd_cycle, ends):
    """ends[k] = y_k. Copy k uses P_k = (cycle_k minus y_{k-1}y_k), from y_{k-1} to y_k."""
    out = []
    for k in range(8):
        base = even_cycle if k % 2 == 0 else odd_cycle
        P = path_without_edge(base, ends[(k - 1) % 8], ends[k])
        out += [x | (GRAY[k] << n) for x in P]
    return out


def lift(n, C, D, walks):
    W1, W2 = walks
    y = [W1[(k + 1) % 8] for k in range(8)]       # y_k = w_{k+1}
    z = [W1[k] for k in range(8)]                 # z_k = w_k (same W1 as C')
    C2 = glue(n, C, D, y)                         # C_k = C (even), D (odd)
    D2 = glue(n, D, C, z)                         # D_k = D (even), C (odd)
    new_walks = []
    for k in range(2):                            # copies g_0, g_1
        w = W2 if k % 2 == 0 else W2[1:] + W2[:1]
        new_walks.append([x | (GRAY[k] << n) for x in w])
    return n + 3, C2, D2, new_walks


def main(path, top):
    d = json.load(open(path))
    n, C, D, W = d["n"], d["C"], d["D"], d["walks"]
    check_base_pair(n, C, D, W, f"Q{n}")
    print(f"Q{n}: base pair OK (from {path})")
    while n + 3 <= top:
        n, C, D, W = lift(n, C, D, W)
        check_base_pair(n, C, D, W, f"Q{n}")
        print(f"  lifted to Q{n}: base pair OK ({1 << n} vertices)")


if __name__ == "__main__":
    main(sys.argv[1], int(sys.argv[2]))
