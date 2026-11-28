import Lifting.Basic

/-!
# The Gray cycle of `Q₃`

`gray k` is the `k`-th vertex of the Hamiltonian cycle `0,1,3,2,6,7,5,4` of `Q₃`.
All facts here are finite checks, proved by `decide`.
-/

namespace Hypercube

/-- The Gray cycle `0,1,3,2,6,7,5,4` of `Q₃`, as bit vectors. -/
def gray (k : ZMod 8) : Fin 3 → Bool :=
  fun b => Nat.testBit ([0, 1, 3, 2, 6, 7, 5, 4].getD k.val 0) b.val

/-- Crossing pair: the (unordered) Gray edge between copies `gray k` and `gray (k+1)`. -/
def IsGrayEdge (k : ZMod 8) (a b : Fin 3 → Bool) : Prop :=
  (a = gray k ∧ b = gray (k + 1)) ∨ (b = gray k ∧ a = gray (k + 1))

instance (k : ZMod 8) (a b : Fin 3 → Bool) : Decidable (IsGrayEdge k a b) := by
  unfold IsGrayEdge; infer_instance

lemma IsGrayEdge.symm {k : ZMod 8} {a b : Fin 3 → Bool} (h : IsGrayEdge k a b) :
    IsGrayEdge k b a := by
  unfold IsGrayEdge at *; tauto

lemma gray_injective : Function.Injective gray := by
  intro a b h
  revert a b; decide

lemma gray_surjective : ∀ g : Fin 3 → Bool, ∃ k, gray k = g := by decide

lemma gray_succ : ∀ k : ZMod 8, ∃ i, gray (k + 1) = flip (gray k) i := by decide

lemma gray_ne_succ (k : ZMod 8) : gray k ≠ gray (k + 1) := by
  revert k; decide

/-- Copies joined by an edge of `Q₃` have indices of different parity. -/
lemma gray_parity : ∀ m m' : ZMod 8, ∀ i : Fin 3,
    gray m' = flip (gray m) i → m.val % 2 ≠ m'.val % 2 := by decide

/-- An edge of `Q₃` is a Gray edge for at most one index. -/
lemma IsGrayEdge.unique : ∀ k m : ZMod 8, ∀ a b : Fin 3 → Bool,
    IsGrayEdge k a b → IsGrayEdge m a b → k = m := by decide

/-- The two opposite edges of a 2-face of `Q₃` are never the same Gray edge. -/
lemma not_isGrayEdge_opposite : ∀ k : ZMod 8, ∀ g : Fin 3 → Bool, ∀ i j : Fin 3, i ≠ j →
    IsGrayEdge k g (flip g i) → ¬ IsGrayEdge k (flip g j) (flip (flip g j) i) := by decide

end Hypercube
