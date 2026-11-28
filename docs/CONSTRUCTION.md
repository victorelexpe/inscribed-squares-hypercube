# Towards every n ≥ 8

**Goal:** prove that \(Q_n\) has a square-free Hamiltonian cycle for every \(n \ge 8\). Status: **proved for every \(n \ge 8\)** (lifting theorem + base pairs for n = 8, 9, 10). The proof of the lifting theorem still needs independent review.

This page separates what is **proved** (on paper, below) from what is **observed** (by computer, with the command that reproduces it).

## Proved

Notation: \(e_i\) is the i-th unit vector, \(\oplus\) is XOR, and "direction i" means the edges \(\{v, v \oplus e_i\}\). A Hamiltonian cycle of \(Q_n\) uses every direction; otherwise it would stay inside a half-cube.

### Lemma 1 (splitting along a dimension)

Let \(C\) be a Hamiltonian cycle of \(Q_{n+1}\) and fix a dimension d. Then:

- In each half \(\{x_d = 0\}\) and \(\{x_d = 1\}\), \(C\) restricts to a set of vertex-disjoint paths covering the half. Each path has at least 2 vertices, because a vertex has only one d-neighbour.
- A vertex is an endpoint of a path in its half **iff** its d-edge is in \(C\). Hence both halves have the same endpoint set \(E\) after dropping coordinate d.
- \(C\) is square-free **iff** all three of the following hold:
  - **(a)** both path covers are square-free inside their half;
  - **(b)** no edge of \(Q_n\) is used in both halves (after dropping coordinate d);
  - **(c)** \(E\) is an independent set of \(Q_n\).

*Proof.* A 2-face either avoids direction d, and lies in one half, which gives (a), or is spanned by d and some e. In the second case its vertices are \(x^0, y^0, x^1, y^1\), with \(y = x \oplus e\) and superscripts for the half. Its two opposite pairs are \(\{x^0y^0, x^1y^1\}\), the same \(Q_n\)-edge in both halves, which gives (b), and \(\{x^0x^1, y^0y^1\}\), two d-edges. Those d-edges are both in \(C\) iff \(x, y \in E\), and \(x \sim y\), which gives (c). ∎

**Corollary (no naive doubling).** If the paths in a half are obtained by deleting edges from a cycle, the two ends of a deleted edge are adjacent endpoints, which violates (c). So "two copies of a square-free cycle, cut and reconnected" never works. More generally, a construction must produce path covers whose endpoints are pairwise non-adjacent.

### Lemma 2 (no small translational symmetry)

No square-free Hamiltonian cycle of \(Q_n\) is invariant under \(v \mapsto v \oplus m\) with \(|m| \in \{1, 2\}\).

*Proof.* If \(m = e_i\), take an edge of \(C\) in a direction \(j \ne i\). Its image is the opposite edge of the face spanned by i and j, so both are in \(C\). If \(m = e_i \oplus e_k\), take an edge \(\{v, v \oplus e_i\}\) of \(C\). Its image \(\{v \oplus e_k, v \oplus e_k \oplus e_i\}\) is the opposite edge in the face spanned by i and k. ∎

### Lemma 3 (antipodal cycles are half-turns)

If a Hamiltonian cycle \(C\) of \(Q_n\), \(n \ge 2\), is invariant under the complement \(v \mapsto \bar v\), then the complement moves every vertex exactly half-way round \(C\). Equivalently, the dimension sequence of \(C\) has the form \(S\,S\), with \(|S| = 2^{n-1}\) and the XOR of \(S\) equal to \(11\dots1\).

*Proof.* The complement induces an involutive symmetry of the cycle: either a rotation by half or a reflection. For an even cycle, a reflection fixes two vertices or swaps the ends of two edges. The complement fixes no vertex, and it swaps the ends of an edge \(\{v, \bar v\}\) only if \(v \sim \bar v\), i.e. \(n = 1\). ∎

**Corollary 3a (odd n).** For odd \(n\), no Hamiltonian cycle of \(Q_n\) is invariant under the complement.

*Proof.* Along the cycle the parity of the Hamming weight alternates, so a half-turn, \(2^{n-1}\) steps with \(2^{n-1}\) even, preserves it. For odd \(n\) the complement changes it, since \(w \mapsto n - w\). This contradicts Lemma 3. ∎

**Lemma 3b (translations).** More generally, if a Hamiltonian cycle is invariant under \(v \mapsto v \oplus m\) with \(|m| \ge 2\), the translation acts as a half-turn. The same argument as Lemma 3 applies: an edge \(\{v, v \oplus m\}\) needs \(|m| = 1\). Hence \(|m|\) must be even, and by Lemma 2, \(|m| \ge 4\). For odd \(n\) the natural candidate is the complement of all but one coordinate (\(|m| = n - 1\)).

### Lifting theorem (from n to n + 3; Theorem 2 of the note)

A **base pair** in \(Q_n\) is \((C, D, W_1, W_2)\) where \(C, D\) are edge-disjoint square-free Hamiltonian cycles of \(Q_n\) and \(W_1, W_2\) are vertex-disjoint 8-cycles \(w_0 w_1 \dots w_7\) whose edges alternate: \(w_0w_1, w_2w_3, w_4w_5, w_6w_7 \in C\) and \(w_1w_2, w_3w_4, w_5w_6, w_7w_0 \in D\).

**Theorem.** If \(Q_n\) has a base pair, so does \(Q_{n+3}\). Hence, if \(Q_8\), \(Q_9\) and \(Q_{10}\) have base pairs, then \(Q_n\) has a square-free Hamiltonian cycle for **every** \(n \ge 8\).

*Proof.* Write \(Q_{n+3} = Q_n \times Q_3\), with copies \(Q_n \times \{g\}\), and fix a Gray cycle \(g_0, \dots, g_7\) of \(Q_3\) with \(g_0 = 0\) (e.g. 0,1,3,2,6,7,5,4). Consecutive \(g_k\) differ in one bit and \(|g_0| = 0\), so \(k\) and \(|g_k|\) have the same parity. Let \(C_k = C\) for even k and \(C_k = D\) for odd k. With \(W_1 = w_0\dots w_7\), put \(y_k = w_{k+1}\) (indices mod 8). Then \(y_{k-1}y_k = w_k w_{k+1} \in C_k\), so \(P_k = C_k - y_{k-1}y_k\) is a Hamiltonian path of \(Q_n\) from \(y_{k-1}\) to \(y_k\).

Let \(C'\) be: \(P_0\) in copy \(g_0\), the edge \((y_0,g_0)(y_0,g_1)\), \(P_1\) in copy \(g_1\), and so on up to \(P_7\) and the edge \((y_7,g_7)(y_7,g_0)\). It is a Hamiltonian cycle of \(Q_{n+3}\). A 2-face of \(Q_{n+3}\) is spanned by two directions, and there are three cases:

1. **Both directions in \(Q_n\).** The face lies in one copy, where \(C'\) is contained in \(C_k\), which is square-free.
2. **One direction e in \(Q_n\), one direction i in \(Q_3\).** The face is \(\{u, u\oplus e\} \times \{g, g \oplus i\}\).
   - Its first opposite pair is the edge \(\{u, u \oplus e\}\) in copies \(g\) and \(g \oplus i\). These copies have different parity, so one part of \(C'\) is contained in \(C\) and the other in \(D\), and \(C \cap D = \emptyset\).
   - Its second pair is two crossing edges between \(g\) and \(g \oplus i\). But \(C'\) has at most one crossing edge between any two copies.
3. **Both directions in \(Q_3\).** The opposite pairs are two crossing edges at the same vertex \(u\) of \(Q_n\). The crossings of \(C'\) are at \(y_0, \dots, y_7\), which are distinct, so there is at most one per vertex.

So \(C'\) is square-free. \(D'\) is built in the same way with the roles of \(C\) and \(D\) swapped, using the same \(W_1\) with \(z_k = w_k\) (then \(z_{k-1}z_k = w_{k-1}w_k \in D\) for even k). It is square-free by the same argument. \(C'\) and \(D'\) are edge-disjoint: inside each copy one is contained in \(C\) and the other in \(D\), and between copies \(g_k\) and \(g_{k+1}\) the crossing of \(C'\) is at \(w_{k+1}\) while that of \(D'\) is at \(w_k \ne w_{k+1}\).

Finally, the copies of \(W_2\) in \(g_0\) and \(g_1\) are two vertex-disjoint 8-cycles alternating between \(C'\) and \(D'\); in \(g_1\), start the labelling one step later. None of their edges was removed, because only edges of \(W_1\) are removed and \(W_2\) is disjoint from \(W_1\). ∎

**Why three new dimensions.** With \(Q_n \times Q_1\), the two crossing edges sit at the ends of a removed edge, so they are opposite edges of a 2-face. With \(Q_n \times Q_2\) and copies alternating between C and D, \(y_0 \dots y_3\) would be a 4-cycle of \(Q_n\) with edges alternately in C and D, i.e. a 2-face whose two C-edges are an inscribed square of C. So \(Q_3\) is the smallest factor for which the scheme can work.

*History:* an earlier version required three 8-cycles, the second one being used for \(D'\). Using \(W_1\) for both cycles works because their crossings between the same two copies are at different vertices.

**Implementation and test.** `hypercube_squares/construction.py` builds the new base pair and re-verifies everything. `tests/test_construction.py` takes a base pair of \(Q_6\) whose cycles do have squares (no other kind exists in \(Q_6\)), lifts it to \(Q_9\), and checks that every inscribed square of \(C'\) and \(D'\) lies inside a single copy. Cases 2 and 3 of the proof say exactly this.

## Observed (computer)

Searches for square-free Hamiltonian cycles of \(Q_8\) invariant under one automorphism, with `python -m hypercube_squares.symmetric --n 8 --aut <spec>`:

| Symmetry | Result |
|---|---|
| complement \(v \mapsto \bar v\) | **exists** (3 s); stored in [`data/symmetric/Q8_antipodal.json`](../data/symmetric/Q8_antipodal.json) |
| cyclic rotation of coordinates | none (UNSAT, instant) |
| rotation + complement | none (UNSAT, instant) |
| XOR with a weight-1 or weight-2 vector | none, as proved in Lemma 2 (also checked by the tests for n = 5..8) |
| swap the two halves of the coordinates | no answer after 40 s |

| n | Half-turn symmetry | Result |
|---|---|---|
| 8 | complement | **exists** (2–3 s), [`data/symmetric/Q8_antipodal.json`](../data/symmetric/Q8_antipodal.json) |
| 9 | complement | impossible (Corollary 3a) |
| 9 | XOR with \(011111111\) | **exists** (15 s, 56 cuts), [`data/symmetric/Q9_halfturn.json`](../data/symmetric/Q9_halfturn.json) |
| 10 | complement | running |

The antipodal \(Q_8\) cycle, starting at 0, is \(S\,S\) with

```
S = 01270235726753752412706506340362364063462536736072672543546540542605204750157457036052172143241041321431074154125015073473173273
```

and edges per dimension 34, 26, 34, 34, 34, 34, 26, 34.

## Base pairs found

| n | Base pair | Consequence (lifting theorem) |
|---|---|---|
| 8 | **found** (`hypercube_squares/pairs.py`, 114 s), [`data/base_pairs/Q8.json`](../data/base_pairs/Q8.json), checked by `verify/check_base_pair.py` | square-free Hamiltonian cycles for **n = 8, 11, 14, 17, …** (n ≡ 2 mod 3); lifted and verified by computer up to Q_20 |
| 9 | **found** (59 s), [`data/base_pairs/Q9.json`](../data/base_pairs/Q9.json) | **n = 9, 12, 15, 18, …**; verified up to Q_18 |
| 10 | **found** (8 s), [`data/base_pairs/Q10.json`](../data/base_pairs/Q10.json) | **n = 10, 13, 16, 19, …**; verified up to Q_19 |

## Reproduce

```bash
python -m hypercube_squares.pairs data/counterexamples/Q8.json      # search a base pair from a square-free cycle
python verify/check_base_pair.py data/base_pairs/*.json             # check the base pairs (standard library only)
python -m hypercube_squares.construction data/base_pairs/Q8.json --up-to 20   # apply the lifting theorem and re-verify
```
