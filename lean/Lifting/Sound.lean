import Lifting.Check
import Lifting.Seq

/-! # Soundness of the kernel-checkable tests -/

set_option linter.unusedSectionVars false

namespace Hypercube.Check

open SimpleGraph Hypercube

/-- The vertex of `Q_n` with binary expansion `a`. -/
def toV (n a : ℕ) : Fin n → Bool := fun i => a.testBit i

/-- The cyclic sequence of vertices stored in `c`. -/
def seqOf (n c : ℕ) : ZMod (2 ^ n) → (Fin n → Bool) := fun t => toV n (get n c t.val)

variable {n : ℕ}

lemma get_lt (X t : ℕ) : get n X t < 2 ^ n := Nat.mod_lt _ (by positivity)

lemma toV_inj {a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (h : toV n a = toV n b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · exact congrFun h ⟨i, hi⟩
  · have hle : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

lemma toV_xor (a : ℕ) {i : ℕ} (hi : i < n) : toV n (a ^^^ 2 ^ i) = flip (toV n a) ⟨i, hi⟩ := by
  funext j
  by_cases h : j = ⟨i, hi⟩
  · subst h; simp [toV, Nat.testBit_two_pow]
  · rw [flip_apply_ne _ h]
    have : i ≠ j.val := fun e => h (Fin.ext e.symm)
    simp [toV, Nat.testBit_two_pow, this]

lemma xor_pow_lt {a i : ℕ} (ha : a < 2 ^ n) (hi : i < n) : a ^^^ 2 ^ i < 2 ^ n :=
  Nat.xor_lt_two_pow ha (Nat.pow_lt_pow_right (by norm_num) hi)

lemma flip_toV {x : ℕ} (i : Fin n) : flip (toV n x) i = toV n (x ^^^ 2 ^ i.val) :=
  (toV_xor x i.isLt).symm

lemma val_succ (hn : 1 ≤ n) (t : ZMod (2 ^ n)) : (t + 1).val = (t.val + 1) % 2 ^ n := by
  have : 2 ^ n ≠ 1 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hn; omega
  rw [ZMod.val_add, ZMod.val_one'' this]

lemma card_vertices : Fintype.card (Fin n → Bool) = 2 ^ n := by simp

/-- What `isCycle` gives. -/
structure Cyc (n c p : ℕ) : Prop where
  two_le : 2 ≤ n
  check : isCycle n c p = true

namespace Cyc

variable {c p : ℕ} (H : Cyc n c p)
include H

lemma pc {t : ℕ} (ht : t < 2 ^ n) : get n p (get n c t) = t := by
  have := (allBelow_iff.mp H.check) t ht
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact this.1

lemma step {t : ℕ} (ht : t < 2 ^ n) :
    ∃ i < n, get n c ((t + 1) % 2 ^ n) = get n c t ^^^ 2 ^ i := by
  have := (allBelow_iff.mp H.check) t ht
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  simpa using anyBelow_iff.mp this.2

lemma injective : Function.Injective (seqOf n c) := by
  intro s t h
  have := toV_inj (get_lt c s.val) (get_lt c t.val) h
  apply ZMod.val_injective
  rw [← H.pc (ZMod.val_lt s), ← H.pc (ZMod.val_lt t), this]

lemma bijective : Function.Bijective (seqOf n c) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨H.injective, by rw [ZMod.card, card_vertices]⟩

lemma seqOf_succ (t : ZMod (2 ^ n)) :
    seqOf n c (t + 1) = toV n (get n c ((t.val + 1) % 2 ^ n)) := by
  have h1n : 1 ≤ n := by have := H.two_le; omega
  show toV n (get n c (t + 1).val) = _
  rw [val_succ h1n]

lemma cp {a : ℕ} (ha : a < 2 ^ n) : get n c (get n p a) = a := by
  obtain ⟨t, ht⟩ := H.bijective.2 (toV n a)
  have e : get n c t.val = a := toV_inj (get_lt _ _) ha ht
  rw [← e, H.pc (ZMod.val_lt t)]

lemma isHamCycle : IsHamCycle (seqGraph (seqOf n c)) := by
  refine seqGraph_isHamCycle ?_ H.injective card_vertices
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) H.two_le
  omega

lemma le_cube : seqGraph (seqOf n c) ≤ cube (Fin n) := by
  intro a b h
  obtain ⟨-, t, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := seqGraph_adj.mp h
  · obtain ⟨i, hi, e⟩ := H.step (ZMod.val_lt t)
    exact ⟨⟨i, hi⟩, by rw [H.seqOf_succ, e, toV_xor _ hi]; rfl⟩
  · obtain ⟨i, hi, e⟩ := H.step (ZMod.val_lt t)
    refine SimpleGraph.Adj.symm (G := cube (Fin n)) ⟨⟨i, hi⟩, ?_⟩
    rw [H.seqOf_succ, e, toV_xor _ hi]; rfl

/-- Every vertex is `toV n a` for an `a < 2^n` in the sequence. -/
lemma exists_toV (v : Fin n → Bool) : ∃ t : ZMod (2 ^ n), v = toV n (get n c t.val) := by
  obtain ⟨t, rfl⟩ := H.bijective.2 v
  exact ⟨t, rfl⟩

lemma isEdge_complete {a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n)
    (h : (seqGraph (seqOf n c)).Adj (toV n a) (toV n b)) : isEdge n c p a b = true := by
  obtain ⟨-, t, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := seqGraph_adj.mp h
  · rw [H.seqOf_succ] at e2
    have e1' : a = get n c t.val := toV_inj ha (get_lt _ _) e1
    have e2' : b = get n c ((t.val + 1) % 2 ^ n) := toV_inj hb (get_lt _ _) e2
    simp [isEdge, e1', H.pc (ZMod.val_lt t), ← e2']
  · rw [H.seqOf_succ] at e2
    have e1' : b = get n c t.val := toV_inj hb (get_lt _ _) e1
    have e2' : a = get n c ((t.val + 1) % 2 ^ n) := toV_inj ha (get_lt _ _) e2
    simp [isEdge, e1', H.pc (ZMod.val_lt t), ← e2']

lemma isEdge_sound {a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) (h : isEdge n c p a b = true) :
    (seqGraph (seqOf n c)).Adj (toV n a) (toV n b) := by
  have h1 : (1 : ZMod (2 ^ n)) ≠ 0 := by
    intro e
    have := congrArg ZMod.val e
    rw [ZMod.val_zero, ZMod.val_one'' (by
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) H.two_le; omega)] at this
    exact one_ne_zero this
  -- the edge from position `get n p x` to the next one
  have key : ∀ x y, x < 2 ^ n → get n c ((get n p x + 1) % 2 ^ n) = y →
      (seqGraph (seqOf n c)).Adj (toV n x) (toV n y) := by
    intro x y hx hy
    have hpx : get n p x < 2 ^ n := get_lt _ _
    have := seqGraph_adj_succ H.injective h1 ((get n p x : ℕ) : ZMod (2 ^ n))
    rw [H.seqOf_succ] at this
    simp only [seqOf, ZMod.val_natCast, Nat.mod_eq_of_lt hpx, H.cp hx] at this
    rwa [hy] at this
  simp only [isEdge, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact key a b ha h
  · exact (key b a hb h).symm

end Cyc

namespace Cyc

variable {c p : ℕ} (H : Cyc n c p)
include H

lemma isEdge_comm (a b : ℕ) : isEdge n c p a b = isEdge n c p b a := by
  simp [isEdge, Bool.or_comm]

/-- An edge found by `isEdge` is a consecutive pair of the sequence. -/
lemma isEdge_pos {x y : ℕ} (hx : x < 2 ^ n) (hy : y < 2 ^ n) (h : isEdge n c p x y = true) :
    ∃ t < 2 ^ n, (get n c t = x ∧ get n c ((t + 1) % 2 ^ n) = y) ∨
                 (get n c t = y ∧ get n c ((t + 1) % 2 ^ n) = x) := by
  simp only [isEdge, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact ⟨get n p x, get_lt _ _, Or.inl ⟨H.cp hx, h⟩⟩
  · exact ⟨get n p y, get_lt _ _, Or.inr ⟨H.cp hy, h⟩⟩

lemma squareFree_sound (h : squareFree n c p = true) : ¬ HasSquare (seqGraph (seqOf n c)) := by
  rintro ⟨v, i, j, hij, h1, h2⟩
  obtain ⟨t0, rfl⟩ := H.exists_toV v
  set x := get n c t0.val
  have hx : x < 2 ^ n := get_lt _ _
  have hi := i.isLt
  have hj := j.isLt
  rw [flip_toV] at h1
  rw [flip_toV, flip_toV] at h2
  have e1 := H.isEdge_complete hx (xor_pow_lt hx hi) h1
  have e2 := H.isEdge_complete (xor_pow_lt hx hj) (xor_pow_lt (xor_pow_lt hx hj) hi) h2
  obtain ⟨t, ht, ho⟩ := H.isEdge_pos hx (xor_pow_lt hx hi) e1
  have hchk := (allBelow_iff.mp ((allBelow_iff.mp h) t ht)) j.val hj
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hchk
  have hij' : i.val ≠ j.val := fun e => hij (Fin.ext e)
  have hpow : (2 : ℕ) ^ i.val ≠ 2 ^ j.val := fun e => hij' (Nat.pow_right_injective le_rfl e)
  rcases ho with ⟨ea, eb⟩ | ⟨ea, eb⟩
  · rw [ea, eb] at hchk
    rcases hchk with hc | hc
    · have := congrArg (Nat.testBit · i.val) hc
      simp [Nat.testBit_two_pow, Ne.symm hij'] at this
    · rw [show x ^^^ 2 ^ i.val ^^^ 2 ^ j.val = x ^^^ 2 ^ j.val ^^^ 2 ^ i.val by
        rw [Nat.xor_assoc, Nat.xor_assoc, Nat.xor_comm (2 ^ i.val)]] at hc
      rw [hc] at e2; exact absurd e2 (by simp)
  · rw [ea, eb] at hchk
    rcases hchk with hc | hc
    · have := congrArg (Nat.testBit · i.val) hc
      simp [Nat.testBit_two_pow, Ne.symm hij'] at this
    · rw [H.isEdge_comm, show x ^^^ 2 ^ i.val ^^^ 2 ^ j.val = x ^^^ 2 ^ j.val ^^^ 2 ^ i.val by
        rw [Nat.xor_assoc, Nat.xor_assoc, Nat.xor_comm (2 ^ i.val)]] at hc
      rw [hc] at e2; exact absurd e2 (by simp)

end Cyc

lemma edgeDisjoint_sound {c pc d pd : ℕ} (Hc : Cyc n c pc) (Hd : Cyc n d pd)
    (h : edgeDisjoint n c d pd = true) :
    Disjoint (seqGraph (seqOf n c)) (seqGraph (seqOf n d)) := by
  rw [disjoint_left]
  intro a b hC hD
  obtain ⟨-, t, ht⟩ := seqGraph_adj.mp hC
  have hchk := (allBelow_iff.mp h) t.val (ZMod.val_lt t)
  simp only [Bool.not_eq_true'] at hchk
  have hα := get_lt (n := n) c t.val
  have hβ := get_lt (n := n) c ((t.val + 1) % 2 ^ n)
  rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [Hc.seqOf_succ] at hD
    have := Hd.isEdge_complete hα hβ hD
    rw [hchk] at this; exact absurd this (by simp)
  · rw [Hc.seqOf_succ] at hD
    have := Hd.isEdge_complete hα hβ hD.symm
    rw [hchk] at this; exact absurd this (by simp)

/-- The 8 vertices stored in `w`. -/
def wOf (n w : ℕ) : ZMod 8 → (Fin n → Bool) := fun k => toV n (get n w k.val)

/-- `w` is an 8-cycle alternating between `c` (even steps) and `d` (odd steps). -/
def walkOK (n c pc d pd w : ℕ) : Bool :=
  allBelow 8 (fun k => if k % 2 = 0 then isEdge n c pc (get n w k) (get n w ((k + 1) % 8))
                       else isEdge n d pd (get n w k) (get n w ((k + 1) % 8))) &&
  allBelow 8 (fun k => allBelow 8 fun l => k == l || get n w k != get n w l)

/-- The 8-cycles `w₁`, `w₂` have no common vertex. -/
def walksDisjoint (n w₁ w₂ : ℕ) : Bool :=
  allBelow 8 fun k => allBelow 8 fun l => get n w₁ k != get n w₂ l

/-- All the tests for a base pair. -/
def checkBasePair (n c pc d pd w₁ w₂ : ℕ) : Bool :=
  isCycle n c pc && isCycle n d pd && squareFree n c pc && squareFree n d pd &&
  edgeDisjoint n c d pd && walkOK n c pc d pd w₁ && walkOK n c pc d pd w₂ &&
  walksDisjoint n w₁ w₂

lemma zmod8_val_succ (k : ZMod 8) : (k + 1).val = (k.val + 1) % 8 := by
  revert k; decide

lemma wOf_injective {c pc d pd w : ℕ} (h : walkOK n c pc d pd w = true) :
    Function.Injective (wOf n w) := by
  intro k l e
  simp only [walkOK, Bool.and_eq_true] at h
  have := (allBelow_iff.mp ((allBelow_iff.mp h.2) k.val (ZMod.val_lt k))) l.val (ZMod.val_lt l)
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at this
  rcases this with h1 | h1
  · exact ZMod.val_injective _ h1
  · exact absurd (toV_inj (get_lt _ _) (get_lt _ _) e) h1

lemma wOf_alt {c pc d pd w : ℕ} (Hc : Cyc n c pc) (Hd : Cyc n d pd)
    (h : walkOK n c pc d pd w = true) (k : ZMod 8) :
    (if k.val % 2 = 0 then seqGraph (seqOf n c) else seqGraph (seqOf n d)).Adj
      (wOf n w k) (wOf n w (k + 1)) := by
  simp only [walkOK, Bool.and_eq_true] at h
  have := (allBelow_iff.mp h.1) k.val (ZMod.val_lt k)
  simp only [wOf, zmod8_val_succ]
  by_cases hk : k.val % 2 = 0
  · simp only [hk, ↓reduceIte] at this ⊢
    exact Hc.isEdge_sound (get_lt _ _) (get_lt _ _) this
  · simp only [hk, ↓reduceIte] at this ⊢
    exact Hd.isEdge_sound (get_lt _ _) (get_lt _ _) this

/-- A base pair of `Q_n` from data passing `checkBasePair`. -/
def basePairOfData (n c pc d pd w₁ w₂ : ℕ) (hn : 2 ≤ n)
    (h : checkBasePair n c pc d pd w₁ w₂ = true) : BasePair (Fin n) :=
  have h' := h
  have Hc : Cyc n c pc := ⟨hn, by simp only [checkBasePair, Bool.and_eq_true] at h'; tauto⟩
  have Hd : Cyc n d pd := ⟨hn, by simp only [checkBasePair, Bool.and_eq_true] at h'; tauto⟩
  have hsc : squareFree n c pc = true := by simp only [checkBasePair, Bool.and_eq_true] at h'; tauto
  have hsd : squareFree n d pd = true := by simp only [checkBasePair, Bool.and_eq_true] at h'; tauto
  have hed : edgeDisjoint n c d pd = true := by
    simp only [checkBasePair, Bool.and_eq_true] at h'; tauto
  have hw₁ : walkOK n c pc d pd w₁ = true := by
    simp only [checkBasePair, Bool.and_eq_true] at h'; tauto
  have hw₂ : walkOK n c pc d pd w₂ = true := by
    simp only [checkBasePair, Bool.and_eq_true] at h'; tauto
  have hwd : walksDisjoint n w₁ w₂ = true := by
    simp only [checkBasePair, Bool.and_eq_true] at h'; tauto
  { C := seqGraph (seqOf n c)
    D := seqGraph (seqOf n d)
    w₁ := wOf n w₁
    w₂ := wOf n w₂
    hC := ⟨Hc.le_cube, Hc.isHamCycle, Hc.squareFree_sound hsc⟩
    hD := ⟨Hd.le_cube, Hd.isHamCycle, Hd.squareFree_sound hsd⟩
    disj := edgeDisjoint_sound Hc Hd hed
    inj₁ := wOf_injective hw₁
    inj₂ := wOf_injective hw₂
    disj_w := fun k l e => by
      have := (allBelow_iff.mp ((allBelow_iff.mp hwd) k.val (ZMod.val_lt k))) l.val (ZMod.val_lt l)
      simp only [bne_iff_ne, ne_eq] at this
      exact this (toV_inj (get_lt _ _) (get_lt _ _) e)
    alt₁ := fun k => by
      have := wOf_alt Hc Hd hw₁ k
      split_ifs at this ⊢ <;> exact this
    alt₂ := fun k => by
      have := wOf_alt Hc Hd hw₂ k
      split_ifs at this ⊢ <;> exact this }

end Hypercube.Check
