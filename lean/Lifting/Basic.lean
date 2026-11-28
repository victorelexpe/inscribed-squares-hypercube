import Mathlib

/-!
# Hypercubes, inscribed squares and base pairs

The hypercube over a finite index type `ι` has vertex set `ι → Bool`; two
vertices are adjacent when they differ in exactly one coordinate.  A subgraph
`H` of the hypercube *contains an inscribed square* if it contains both edges of
an opposite pair of some 2-face: the edges `v, v ⊕ eᵢ` and `v ⊕ eⱼ, v ⊕ eⱼ ⊕ eᵢ`
for some `i ≠ j`.
-/

namespace Hypercube

variable {ι : Type*} [DecidableEq ι]

/-- `flip v i` is `v` with coordinate `i` flipped (`v ⊕ eᵢ`). -/
def flip (v : ι → Bool) (i : ι) : ι → Bool := Function.update v i (!v i)

@[simp] lemma flip_apply_self (v : ι → Bool) (i : ι) : flip v i i = !v i := by
  simp [flip]

lemma flip_apply_ne (v : ι → Bool) {i j : ι} (h : j ≠ i) : flip v i j = v j := by
  simp [flip, Function.update_of_ne h]

@[simp] lemma flip_flip (v : ι → Bool) (i : ι) : flip (flip v i) i = v := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [flip_apply_ne _ h]

lemma flip_ne (v : ι → Bool) (i : ι) : flip v i ≠ v := by
  intro h
  have := congrFun h i
  simp at this

lemma flip_comm (v : ι → Bool) (i j : ι) : flip (flip v i) j = flip (flip v j) i := by
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j
  · subst hi; subst hj; rfl
  · subst hi; simp [flip_apply_ne _ hj]
  · subst hj; simp [flip_apply_ne _ hi]
  · simp [flip_apply_ne _ hi, flip_apply_ne _ hj]

lemma flip_inj {v : ι → Bool} {i j : ι} (h : flip v i = flip v j) : i = j := by
  by_contra hij
  have := congrFun h i
  rw [flip_apply_self, flip_apply_ne _ hij] at this
  simp at this

lemma flip_left_inj {u v : ι → Bool} {i : ι} (h : flip u i = flip v i) : u = v := by
  simpa using congrArg (flip · i) h

/-- The hypercube graph on `ι → Bool`. -/
def cube (ι : Type*) [DecidableEq ι] : SimpleGraph (ι → Bool) where
  Adj u v := ∃ i, v = flip u i
  symm := ⟨fun u v => by
    rintro ⟨i, rfl⟩
    exact ⟨i, (flip_flip u i).symm⟩⟩
  loopless := ⟨fun u => by
    rintro ⟨i, h⟩
    exact flip_ne u i h.symm⟩

/-- `H` contains an inscribed square: both edges of an opposite pair of a 2-face. -/
def HasSquare (H : SimpleGraph (ι → Bool)) : Prop :=
  ∃ v i j, i ≠ j ∧ H.Adj v (flip v i) ∧ H.Adj (flip v j) (flip (flip v j) i)

/-- A Hamiltonian cycle, as a spanning subgraph: every vertex has exactly two
neighbours and the subgraph is connected.  (For finite graphs this is equivalent
to being the edge set of a Hamiltonian cycle; see `IsHamCycle.exists_walk`.) -/
structure IsHamCycle {V : Type*} (H : SimpleGraph V) : Prop where
  ncard_neighborSet : ∀ v, (H.neighborSet v).ncard = 2
  connected : H.Connected

/-- A square-free Hamiltonian cycle of the hypercube over `ι`. -/
structure IsSquareFreeHamCycle (H : SimpleGraph (ι → Bool)) : Prop where
  le_cube : H ≤ cube ι
  ham : IsHamCycle H
  square_free : ¬ HasSquare H

/-- A base pair: edge-disjoint square-free Hamiltonian cycles `C`, `D` and two
vertex-disjoint 8-cycles `w₁`, `w₂` whose edges alternate between `C` and `D`
(`wₖ wₖ₊₁ ∈ C` for even `k`, `∈ D` for odd `k`). -/
structure BasePair (ι : Type*) [DecidableEq ι] where
  C : SimpleGraph (ι → Bool)
  D : SimpleGraph (ι → Bool)
  w₁ : ZMod 8 → (ι → Bool)
  w₂ : ZMod 8 → (ι → Bool)
  hC : IsSquareFreeHamCycle C
  hD : IsSquareFreeHamCycle D
  disj : Disjoint C D
  inj₁ : Function.Injective w₁
  inj₂ : Function.Injective w₂
  disj_w : ∀ k l, w₁ k ≠ w₂ l
  alt₁ : ∀ k : ZMod 8, (if k.val % 2 = 0 then C else D).Adj (w₁ k) (w₁ (k + 1))
  alt₂ : ∀ k : ZMod 8, (if k.val % 2 = 0 then C else D).Adj (w₂ k) (w₂ (k + 1))

end Hypercube
