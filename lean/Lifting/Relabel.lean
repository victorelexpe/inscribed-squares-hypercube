import Lifting.Basic

/-! # Base pairs are invariant under relabelling the coordinates -/

set_option linter.unusedSectionVars false

namespace Hypercube

open SimpleGraph

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ)

/-- `v ↦ v ∘ e`. -/
def relabelEquiv : (κ → Bool) ≃ (ι → Bool) := Equiv.arrowCongr e.symm (Equiv.refl Bool)

lemma relabelEquiv_apply (v : κ → Bool) : relabelEquiv e v = v ∘ e := by
  funext i; simp [relabelEquiv, Equiv.arrowCongr_apply]

lemma relabel_flip (v : κ → Bool) (i : ι) :
    relabelEquiv e (flip v (e i)) = flip (relabelEquiv e v) i := by
  funext j
  rw [relabelEquiv_apply, relabelEquiv_apply]
  by_cases h : j = i
  · subst h; simp
  · simp only [Function.comp_apply]
    rw [flip_apply_ne _ (fun h' => h (e.injective h')), flip_apply_ne _ h]
    rfl

lemma relabel_flip' (v : κ → Bool) (i : κ) :
    relabelEquiv e (flip v i) = flip (relabelEquiv e v) (e.symm i) := by
  simpa using relabel_flip e v (e.symm i)

/-- The graph `G` with coordinates relabelled by `e`. -/
def relabelGraph (G : SimpleGraph (ι → Bool)) : SimpleGraph (κ → Bool) :=
  G.comap (relabelEquiv e)

lemma relabel_isHamCycle {G : SimpleGraph (ι → Bool)} (h : IsHamCycle G) :
    IsHamCycle (relabelGraph e G) := by
  refine ⟨fun v => ?_, (Iso.comap (relabelEquiv e) G).connected_iff.mpr h.connected⟩
  have : (relabelGraph e G).neighborSet v = relabelEquiv e ⁻¹' G.neighborSet (relabelEquiv e v) := by
    ext w; simp [relabelGraph]
  rw [this, Set.ncard_preimage_of_injective_subset_range (relabelEquiv e).injective (by simp),
    h.ncard_neighborSet]

lemma relabel_le_cube {G : SimpleGraph (ι → Bool)} (h : G ≤ cube ι) :
    relabelGraph e G ≤ cube κ := by
  intro a b hab
  obtain ⟨i, hi⟩ := h hab
  refine ⟨e i, (relabelEquiv e).injective ?_⟩
  rw [relabel_flip, hi]

lemma relabel_squareFree {G : SimpleGraph (ι → Bool)} (h : ¬ HasSquare G) :
    ¬ HasSquare (relabelGraph e G) := by
  rintro ⟨v, i, j, hij, h1, h2⟩
  apply h
  refine ⟨relabelEquiv e v, e.symm i, e.symm j, fun h' => hij (e.symm.injective h'), ?_, ?_⟩
  · simpa only [relabelGraph, comap_adj, relabel_flip'] using h1
  · simpa only [relabelGraph, comap_adj, relabel_flip'] using h2

/-- Relabel a base pair. -/
def BasePair.relabel (P : BasePair ι) : BasePair κ where
  C := relabelGraph e P.C
  D := relabelGraph e P.D
  w₁ := (relabelEquiv e).symm ∘ P.w₁
  w₂ := (relabelEquiv e).symm ∘ P.w₂
  hC := ⟨relabel_le_cube e P.hC.le_cube, relabel_isHamCycle e P.hC.ham,
         relabel_squareFree e P.hC.square_free⟩
  hD := ⟨relabel_le_cube e P.hD.le_cube, relabel_isHamCycle e P.hD.ham,
         relabel_squareFree e P.hD.square_free⟩
  disj := by
    rw [disjoint_left]
    intro a b h1 h2
    exact disjoint_left.mp P.disj _ _ h1 h2
  inj₁ := (relabelEquiv e).symm.injective.comp P.inj₁
  inj₂ := (relabelEquiv e).symm.injective.comp P.inj₂
  disj_w := fun k l h => P.disj_w k l ((relabelEquiv e).symm.injective h)
  alt₁ := fun k => by
    have := P.alt₁ k
    split_ifs at this ⊢ <;> simpa [relabelGraph] using this
  alt₂ := fun k => by
    have := P.alt₂ k
    split_ifs at this ⊢ <;> simpa [relabelGraph] using this

end Hypercube
