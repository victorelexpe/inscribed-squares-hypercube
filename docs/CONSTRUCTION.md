# Towards every n ≥ 8

**Goal:** prove that \(Q_n\) has a square-free Hamiltonian cycle for every \(n \ge 8\). Known so far: n = 8, 9, 10, found by computer.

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

## Observed (computer)

Searches for square-free Hamiltonian cycles of \(Q_8\) invariant under one automorphism, with `python symmetric_search.py --n 8 --aut <spec>`:

| Symmetry | Result |
|---|---|
| complement \(v \mapsto \bar v\) | **exists** (3 s); stored in [`data/Q8_antipodal_square_free_cycle.json`](../data/Q8_antipodal_square_free_cycle.json) |
| cyclic rotation of coordinates | none (UNSAT, instant) |
| rotation + complement | none (UNSAT, instant) |
| XOR with a weight-1 or weight-2 vector | none, as proved in Lemma 2 (also checked by the tests for n = 5..8) |
| swap the two halves of the coordinates | no answer after 40 s |

| n | Half-turn symmetry | Result |
|---|---|---|
| 8 | complement | **exists** (2–3 s), [`data/Q8_antipodal_square_free_cycle.json`](../data/Q8_antipodal_square_free_cycle.json) |
| 9 | complement | impossible (Corollary 3a) |
| 9 | XOR with \(011111111\) | **exists** (15 s, 56 cuts), [`data/Q9_halfturn_square_free_cycle.json`](../data/Q9_halfturn_square_free_cycle.json) |
| 10 | complement | running |

The antipodal \(Q_8\) cycle, starting at 0, is \(S\,S\) with

```
S = 01270235726753752412706506340362364063462536736072672543546540542605204750157457036052172143241041321431074154125015073473173273
```

and edges per dimension 34, 26, 34, 34, 34, 34, 26, 34.

## Plan

1. **Half-turn symmetric cycles for n = 9, 10, 11.** Use the complement for even n, and the translation by \(m = 011\dots1\) for odd n (Corollary 3a). If such cycles exist, compare the blocks \(S\) across n and look for a rule that builds \(S_{n+1}\) from \(S_n\).
   ```bash
   python symmetric_search.py --n 10 --aut complement --time_limit 3600
   python symmetric_search.py --n 9 --aut xor:011111111 --time_limit 3600
   ```
2. **Other involutions** for n = 9, 10, for example a transposition of two coordinates combined with the complement: `--aut perm:1,0,2,3,4,5,6,7,8:111111111`.
3. **Use Lemma 1 as the induction step.** To go from n to n + 1 it suffices to find two square-free path covers of \(Q_n\) satisfying (b) and (c) that join into one cycle. The target is a family of such pairs, built from the cycle of \(Q_n\) and an automorphism, whose correctness can be checked by hand.
