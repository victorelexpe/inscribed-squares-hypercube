import Lifting.Ham

/-! # The lifting theorem: a base pair in `Q_n` gives one in `Q_{n+3}` -/

set_option linter.unusedSectionVars false

namespace Hypercube

open SimpleGraph

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

lemma parity_sub_one : ∀ k : ZMod 8, ((k - 1).val % 2 = 0) ↔ ¬ (k.val % 2 = 0) := by decide
lemma parity_add_one : ∀ k : ZMod 8, ((k + 1).val % 2 = 0) ↔ ¬ (k.val % 2 = 0) := by decide
lemma succ_ne_self : ∀ k : ZMod 8, k + 1 ≠ k := by decide
lemma gray_zero_ne_one : gray 0 ≠ gray 1 := by decide
lemma val_one_parity : ¬ ((1 : ZMod 8).val % 2 = 0) := by decide

/-- **Lifting theorem.** A base pair in `Q_n` gives a base pair in `Q_{n+3}`. -/
def BasePair.lifted (P : BasePair ι) : BasePair (ι ⊕ Fin 3) := by
  classical
  let A : ZMod 8 → SimpleGraph (ι → Bool) := fun k => if k.val % 2 = 0 then P.C else P.D
  let B : ZMod 8 → SimpleGraph (ι → Bool) := fun k => if k.val % 2 = 0 then P.D else P.C
  let y : ZMod 8 → (ι → Bool) := fun k => P.w₁ (k + 1)
  let z : ZMod 8 → (ι → Bool) := fun k => P.w₁ k
  have hyA : ∀ k, (A k).Adj (y (k - 1)) (y k) := fun k => by
    simpa [A, y] using P.alt₁ k
  have hzB : ∀ k, (B k).Adj (z (k - 1)) (z k) := fun k => by
    have := P.alt₁ (k - 1)
    by_cases hk : k.val % 2 = 0
    · simp only [(parity_sub_one k).not.mpr (not_not.mpr hk), ↓reduceIte, sub_add_cancel] at this
      simpa [B, z, hk] using this
    · simp only [(parity_sub_one k).mpr hk, ↓reduceIte, sub_add_cancel] at this
      simpa [B, z, hk] using this
  have hA : ∀ k, IsSquareFreeHamCycle (A k) := fun k => by
    by_cases hk : k.val % 2 = 0 <;> simp [A, hk, P.hC, P.hD]
  have hB : ∀ k, IsSquareFreeHamCycle (B k) := fun k => by
    by_cases hk : k.val % 2 = 0 <;> simp [B, hk, P.hC, P.hD]
  have hparA : ∀ m m' : ZMod 8, m.val % 2 ≠ m'.val % 2 → Disjoint (A m) (A m') := by
    intro m m' h
    by_cases hm : m.val % 2 = 0
    · have : ¬ m'.val % 2 = 0 := by omega
      simpa [A, hm, this] using P.disj
    · have : m'.val % 2 = 0 := by omega
      simpa [A, hm, this] using P.disj.symm
  have hparB : ∀ m m' : ZMod 8, m.val % 2 ≠ m'.val % 2 → Disjoint (B m) (B m') := by
    intro m m' h
    by_cases hm : m.val % 2 = 0
    · have : ¬ m'.val % 2 = 0 := by omega
      simpa [B, hm, this] using P.disj.symm
    · have : m'.val % 2 = 0 := by omega
      simpa [B, hm, this] using P.disj
  have hAB : ∀ k, Disjoint (A k) (B k) := fun k => by
    by_cases hk : k.val % 2 = 0
    · simpa [A, B, hk] using P.disj
    · simpa [A, B, hk] using P.disj.symm
  have hyinj : Function.Injective y := fun a b h => add_right_cancel (P.inj₁ h)
  have hzinj : Function.Injective z := P.inj₁
  -- copies of `w₂` avoid the removed edges, which are edges of `w₁`
  have hcopy : ∀ (G : ZMod 8 → SimpleGraph (ι → Bool)) (t : ZMod 8 → (ι → Bool)),
      (∀ k, ∃ a b, t k = P.w₁ a ∧ t (k - 1) = P.w₁ b) →
      ∀ k l, (G k).Adj (P.w₂ l) (P.w₂ (l + 1)) →
        (Hypercube.lift G t).Adj (pair (P.w₂ l) (gray k)) (pair (P.w₂ (l + 1)) (gray k)) := by
    intro G t ht k l hadj
    refine Or.inl ⟨rfl, k, rfl, ?_⟩
    simp only [path, deleteEdges_adj, Set.mem_singleton_iff, L_pair, Sym2.eq_iff]
    obtain ⟨a, b, ha, hb⟩ := ht k
    refine ⟨hadj, ?_⟩
    rintro (⟨h1, -⟩ | ⟨h1, -⟩)
    · exact P.disj_w b l (hb ▸ h1).symm
    · exact P.disj_w a l (ha ▸ h1).symm
  have hty : ∀ k, ∃ a b, y k = P.w₁ a ∧ y (k - 1) = P.w₁ b := fun k => ⟨_, _, rfl, rfl⟩
  have htz : ∀ k, ∃ a b, z k = P.w₁ a ∧ z (k - 1) = P.w₁ b := fun k => ⟨_, _, rfl, rfl⟩
  exact
  { C := Hypercube.lift A y
    D := Hypercube.lift B z
    w₁ := fun k => pair (P.w₂ k) (gray 0)
    w₂ := fun k => pair (P.w₂ (k + 1)) (gray 1)
    hC := ⟨lift_le_cube fun k => (hA k).le_cube, lift_isHamCycle (fun k => (hA k).ham) hyA,
           lift_squareFree (fun k => (hA k).square_free) hparA hyinj⟩
    hD := ⟨lift_le_cube fun k => (hB k).le_cube, lift_isHamCycle (fun k => (hB k).ham) hzB,
           lift_squareFree (fun k => (hB k).square_free) hparB hzinj⟩
    disj := lift_disjoint hAB fun k h => succ_ne_self k (P.inj₁ h)
    inj₁ := fun a b h => P.inj₂ (pair_eq_pair.mp h).1
    inj₂ := fun a b h => add_right_cancel (P.inj₂ (pair_eq_pair.mp h).1)
    disj_w := fun k l h => gray_zero_ne_one (pair_eq_pair.mp h).2
    alt₁ := fun k => by
      have h := P.alt₂ k
      by_cases hk : k.val % 2 = 0
      · simp only [hk, ↓reduceIte] at h ⊢
        exact hcopy A y hty 0 k (by simpa [A] using h)
      · simp only [hk, ↓reduceIte] at h ⊢
        exact hcopy B z htz 0 k (by simpa [B] using h)
    alt₂ := fun k => by
      have h := P.alt₂ (k + 1)
      have e : k + 1 + 1 = k + 2 := by ring
      by_cases hk : k.val % 2 = 0
      · simp only [(parity_add_one k).not.mpr (not_not.mpr hk), ↓reduceIte] at h
        simp only [hk, ↓reduceIte]
        have := hcopy A y hty 1 (k + 1) (by simpa [A, val_one_parity] using h)
        simpa [e] using this
      · simp only [(parity_add_one k).mpr hk, ↓reduceIte] at h
        simp only [hk, ↓reduceIte]
        have := hcopy B z htz 1 (k + 1) (by simpa [B, val_one_parity] using h)
        simpa [e] using this }

end Hypercube
