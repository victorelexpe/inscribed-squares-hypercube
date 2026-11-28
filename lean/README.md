# Lean formalization: square-free Hamiltonian cycles of Q_n for every n ≥ 8

This is a machine-checked proof, in Lean 4 with Mathlib, of the "if" direction of the main theorem:

```lean
theorem Hypercube.exists_squareFree_hamiltonianCycle (n : ℕ) (hn : 8 ≤ n) :
    ∃ (v : Fin n → Bool) (p : (cube (Fin n)).Walk v v), p.IsHamiltonianCycle ∧
      ¬ ∃ u i j, i ≠ j ∧ s(u, flip u i) ∈ p.edges ∧ s(flip u j, flip (flip u j) i) ∈ p.edges
```

`cube (Fin n)` is the hypercube on `Fin n → Bool` (adjacent = differ in one coordinate), `flip u i` is `u ⊕ eᵢ`, and `Walk.IsHamiltonianCycle` is Mathlib's definition. The two edges `u, u ⊕ eᵢ` and `u ⊕ eⱼ, u ⊕ eⱼ ⊕ eᵢ` are an opposite pair of a 2-face, so the statement says exactly that the cycle has no inscribed square.

The proof uses only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`): no `sorry`, no `native_decide`. The finite checks on the base pairs of Q_8, Q_9 and Q_10 are evaluated by the Lean kernel (`decide +kernel`).

The "only if" direction (n ≤ 7) is not formalized here; it rests on the DRAT certificates described in [`docs/CERTIFICATES.md`](../docs/CERTIFICATES.md).

## Check it

```bash
cd lean
lake exe cache get      # download the compiled Mathlib (about 5 GB)
lake build              # about 1 minute on a laptop once Mathlib is downloaded
```

To print the axioms, create `Axioms.lean` containing

```lean
import Lifting
#print axioms Hypercube.exists_squareFree_hamiltonianCycle
```

and run `lake env lean Axioms.lean`.

Tested with Lean 4.36.0 and Mathlib `v4.36.0` (see `lean-toolchain` and `lake-manifest.json`).

## Files

| File | Content |
|---|---|
| `Lifting/Basic.lean` | the hypercube, `flip`, inscribed squares (`HasSquare`), Hamiltonian cycles as spanning subgraphs (`IsHamCycle`: every vertex has two neighbours, connected), base pairs (Definition 2 of the note) |
| `Lifting/Gray.lean` | the Gray cycle `0,1,3,2,6,7,5,4` of Q_3 and its finite properties (`decide`) |
| `Lifting/Lift.lean` | the lifted cycle C′ in Q_n × Q_3; it lies in the hypercube, it is square-free (the three cases of the note), and C′, D′ are edge-disjoint |
| `Lifting/Ham.lean` | C′ is a Hamiltonian cycle: every vertex has exactly two neighbours, and C′ is connected |
| `Lifting/Main.lean` | **lifting theorem** (`BasePair.lifted`): a base pair of Q_n gives one of Q_{n+3}, including the new 8-cycles |
| `Lifting/Relabel.lean` | base pairs are preserved by relabelling coordinates (used for `Fin n ⊕ Fin 3 ≃ Fin (n+3)`) |
| `Lifting/Seq.lean` | a cyclic sequence of distinct vertices through all vertices is a Hamiltonian cycle |
| `Lifting/Check.lean`, `Lifting/Sound.lean` | Boolean tests on encoded data and their soundness proofs |
| `Lifting/Data/Q8.lean`, `Q9.lean`, `Q10.lean` | the base pairs of `data/base_pairs/`, encoded as natural numbers (regenerate with `python lean/gen_data.py`) |
| `Lifting/Theorem.lean` | base pairs for every n ≥ 8, and the final theorem; `IsHamCycle.exists_walk` links `IsHamCycle` to Mathlib's `Walk.IsHamiltonianCycle` |

What a reviewer has to trust: the Lean kernel, Mathlib's definitions of walks and Hamiltonian cycles, and the four definitions in `Basic.lean` used in the final statement (`flip`, `cube`). Everything else is proved.
