import Lifting.Basic

/-! # The cycle through a cyclic sequence of distinct vertices -/

set_option linter.unusedSectionVars false

namespace Hypercube

open SimpleGraph

variable {V : Type*} {N : ℕ} [NeZero N]

/-- The graph whose edges are `f t, f (t+1)` for `t : ZMod N`. -/
def seqGraph (f : ZMod N → V) : SimpleGraph V :=
  SimpleGraph.fromRel fun a b => ∃ t, a = f t ∧ b = f (t + 1)

lemma seqGraph_adj {f : ZMod N → V} {a b : V} :
    (seqGraph f).Adj a b ↔ a ≠ b ∧ ∃ t, (a = f t ∧ b = f (t + 1)) ∨ (b = f t ∧ a = f (t + 1)) := by
  simp only [seqGraph, fromRel_adj]
  constructor
  · rintro ⟨h, ⟨t, ht⟩ | ⟨t, ht⟩⟩
    exacts [⟨h, t, Or.inl ht⟩, ⟨h, t, Or.inr ht⟩]
  · rintro ⟨h, t, ht | ht⟩
    exacts [⟨h, Or.inl ⟨t, ht⟩⟩, ⟨h, Or.inr ⟨t, ht⟩⟩]

lemma seqGraph_adj_succ {f : ZMod N → V} (hf : Function.Injective f) (h1 : (1 : ZMod N) ≠ 0)
    (t : ZMod N) : (seqGraph f).Adj (f t) (f (t + 1)) :=
  seqGraph_adj.mpr ⟨fun h => h1 (by simpa using (hf h).symm), t, Or.inl ⟨rfl, rfl⟩⟩

variable [Fintype V]

theorem seqGraph_isHamCycle (hN : 3 ≤ N) {f : ZMod N → V} (hf : Function.Injective f)
    (hcard : Fintype.card V = N) : IsHamCycle (seqGraph f) := by
  have h1 : (1 : ZMod N) ≠ 0 := by
    intro h
    have := congrArg ZMod.val h
    rw [ZMod.val_zero, ZMod.val_one'' (by omega)] at this
    exact one_ne_zero this
  have h2 : (2 : ZMod N) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 2 N).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hf, by rw [ZMod.card, hcard]⟩
  refine ⟨fun v => ?_, ?_⟩
  · obtain ⟨t, rfl⟩ := hbij.2 v
    have hset : (seqGraph f).neighborSet (f t) = {f (t + 1), f (t - 1)} := by
      ext b
      rw [mem_neighborSet, seqGraph_adj]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨-, s, ⟨hs, rfl⟩ | ⟨rfl, hs⟩⟩
        · exact Or.inl (by rw [hf hs])
        · exact Or.inr (by rw [show s = t - 1 by rw [hf hs]; ring])
      · rintro (rfl | rfl)
        · exact ⟨fun h => h1 (by simpa using (hf h).symm), t, Or.inl ⟨rfl, rfl⟩⟩
        · refine ⟨fun h => h1 ?_, t - 1, Or.inr ⟨rfl, by ring_nf⟩⟩
          have := hf h
          linear_combination this
    rw [hset, Set.ncard_pair]
    intro h
    apply h2
    have := hf h
    linear_combination this
  · have : Nonempty V := ⟨f 0⟩
    have hr : ∀ n : ℕ, (seqGraph f).Reachable (f 0) (f n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        refine ih.trans ?_
        have := (seqGraph_adj_succ hf h1 (n : ZMod N)).reachable
        simpa using this
    refine Connected.mk fun a b => ?_
    obtain ⟨s, rfl⟩ := hbij.2 a
    obtain ⟨t, rfl⟩ := hbij.2 b
    have hs := hr s.val
    have ht := hr t.val
    rw [ZMod.natCast_zmod_val] at hs ht
    exact hs.symm.trans ht

end Hypercube
