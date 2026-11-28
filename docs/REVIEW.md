# Reviewer's guide

This page is for someone checking the result:

> For \(n \ge 2\), \(Q_n\) has a Hamiltonian cycle with no inscribed square **if and only if** \(n \ge 8\).

The proof has three parts. Each can be checked on its own, and each is listed with the specific claims worth checking.

| Part | Type | Where |
|---|---|---|
| A. No square-free 2-factor for \(n \le 7\) | computer, certified | [CERTIFICATES.md](CERTIFICATES.md), `hypercube_squares/cnf.py` |
| B. Lifting theorem: base pair in \(Q_n\) ⇒ base pair in \(Q_{n+3}\) | proof on paper, **formally verified in Lean** | [paper/note.pdf](../paper/note.pdf), §2; [`lean/`](../lean) |
| C. Base pairs for \(n = 8, 9, 10\) | finite data, **checked by the Lean kernel** | `data/base_pairs/*.json`; [`lean/`](../lean) |

B and C together give every \(n \ge 8\), since every \(n \ge 8\) is 8, 9 or 10 plus a multiple of 3.

**B and C are formally verified.** [`lean/`](../lean) proves in Lean 4 with Mathlib that for every n ≥ 8, \(Q_n\) has a Hamiltonian cycle (Mathlib's `Walk.IsHamiltonianCycle`) with no opposite pair of a 2-face among its edges. It uses only the standard axioms (no `sorry`, no `native_decide`); the base pairs are checked by the kernel. To trust it you only need the statement in [`lean/README.md`](../lean/README.md) and the definitions of `cube` and `flip`. The checklist below is for reading the paper proof.

## 0. Definitions

- [ ] An *inscribed square* is a 2-face of \(Q_n\) whose two edges of **one** opposite pair both belong to the cycle. This matches Sagols and Morales-Luna's "straight or twisted square": both count, whatever the direction of traversal.
- [ ] A *base pair* (Definition 2 of the note) is: two **edge-disjoint** square-free Hamiltonian cycles \(C, D\), plus two **vertex-disjoint** 8-cycles \(W_1, W_2\) whose edges alternate C, D, C, D, …

## A. Dimensions n ≤ 7 (certificates)

What to check is that the formula \(F_n\) says what it claims; the DRAT proofs then do the rest.

- [ ] **Variables:** one per edge of \(Q_n\).
- [ ] **At least 2 edges per vertex:** for each vertex and each \(j\), a clause with all incident edges except the j-th. Together these say that no \(n-1\) of the n edges are all false.
- [ ] **At most 2 edges per vertex:** \(\lnot a \lor \lnot b \lor \lnot c\) for every triple of incident edges.
- [ ] **No inscribed square:** for every face and each opposite pair, \(\lnot x \lor \lnot y\).
- [ ] **No symmetry-breaking clauses** in the `--no-symmetry` formulas.
- [ ] Regenerate the formula and compare its SHA-256 with [CERTIFICATES.md](CERTIFICATES.md); check the DRAT proof with `drat-trim`.
- [ ] \(n = 2\): the only 2-factor of \(Q_2\) is the 4-cycle itself.

Unsatisfiable \(F_n\) means no square-free 2-factor, hence no square-free Hamiltonian cycle.

## B. Lifting theorem (n → n + 3)

The full proof is in the note. These are the steps where an error would most likely hide.

1. [ ] **Setup:** \(Q_{n+3} = Q_n \times Q_3\), and \(g_0 \dots g_7\) is a Hamiltonian cycle of \(Q_3\) with \(g_0 = 0\), e.g. 0,1,3,2,6,7,5,4. Check that \(|g_k| \equiv k \pmod 2\); this uses \(g_0 = 0\) and that each step flips one bit.
2. [ ] **Labelling:** \(y_k = w_{k+1}\), so \(y_{k-1}y_k = w_k w_{k+1}\). This edge is in C for even k and in D for odd k, i.e. in \(C_k\), the cycle used in copy \(g_k\).
3. [ ] **Paths:** removing one edge \(\{y_{k-1}, y_k\}\) from the Hamiltonian cycle \(C_k\) leaves a Hamiltonian path of \(Q_n\) with exactly those ends.
4. [ ] **Hamiltonicity of C′:** the paths are joined by the crossing edges \((y_k, g_k)(y_k, g_{k+1})\). Check that path k ends at \(y_k\), path k+1 starts at \(y_k\), and the last crossing returns to the start of path 0.
5. [ ] **Every 2-face is covered:** the face types are QnQn, QnQ3 and Q3Q3.
6. [ ] **QnQ3 faces, first pair:** the same \(Q_n\)-edge in copies \(g\) and \(g \oplus e_i\). These copies have opposite parity, so one uses C and the other D, and \(C \cap D = \emptyset\).
7. [ ] **QnQ3 faces, second pair:** two crossing edges between the same two copies. C′ has exactly one crossing edge per consecutive pair of the Gray cycle, and the 8 pairs are distinct edges of \(Q_3\).
8. [ ] **Q3Q3 faces:** both opposite pairs are crossing edges at one vertex \(u\). Crossings of C′ are only at \(y_0..y_7\), which are distinct because \(W_1\) is a cycle.
9. [ ] **D′:** roles of C and D swapped, using the same \(W_1\) with \(z_k = w_k\). Check that \(z_{k-1}z_k = w_{k-1}w_k\) lies in D for even k and in C for odd k.
10. [ ] **C′ ∩ D′ = ∅:** inside a copy, one is in C and the other in D. Between copies \(g_k\) and \(g_{k+1}\), C′ crosses at \(y_k = w_{k+1}\) and D′ at \(z_k = w_k\); these differ, and there are no crossings between other pairs of copies.
11. [ ] **New 8-cycles:** copies of \(W_2\) in \(g_0\) and \(g_1\).
    - Check the alternation: in \(g_1\), start the labelling one step later.
    - Check that none of their edges was removed: only edges of \(W_1\) are removed (\(y_{k-1}y_k\) and \(z_{k-1}z_k\)), and \(W_2\) is disjoint from \(W_1\).
    - Check that the two copies are vertex-disjoint (they lie in different copies).

**Empirical support** (not a substitute for checking the proof):

- `tests/test_construction.py` lifts a base pair of \(Q_6\) whose cycles do have squares, and checks that every inscribed square of the lifted cycles stays inside a single copy. Cases 6–8 above say exactly that.
- `hypercube_squares/construction.py` applies the construction for every n ≤ 20 and re-verifies the output.
- `verify/check_lifting.py` is a second, standalone implementation written only from the text of the note (standard library, no imports from this repo). It agrees with the first for every n ≤ 20.

## C. Base pairs for n = 8, 9, 10

```bash
python verify/check_base_pair.py data/base_pairs/Q8.json data/base_pairs/Q9.json data/base_pairs/Q10.json
```

The script uses only the Python standard library. It checks:
- both cycles are Hamiltonian;
- every 2-face, for square-freeness;
- edge-disjointness of C and D;
- alternation and disjointness of the two 8-cycles.

Hashes are in [CERTIFICATES.md](CERTIFICATES.md).

## Known limits

- Part A relies on the correctness of kissat's output **as checked by drat-trim**, and on the formula being right (step A).
- Part B was written with the help of an AI assistant and **has not yet been reviewed by an independent mathematician**. Its correctness, together with part C, is established by the Lean proof in [`lean/`](../lean); a human reading of the paper proof is still welcome, and this guide exists for it.
