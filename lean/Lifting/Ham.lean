import Lifting.Lift

/-! # The lift is a Hamiltonian cycle -/

set_option linter.unusedSectionVars false

namespace Hypercube

open SimpleGraph

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {A : ZMod 8 → SimpleGraph (ι → Bool)} {y : ZMod 8 → (ι → Bool)}

lemma eq_pair_iff {x : ι ⊕ Fin 3 → Bool} {u g} : x = pair u g ↔ L x = u ∧ R x = g := by
  rw [← pair_eq_pair, pair_L_R]

lemma exists_other {α : Type*} {s : Set α} {a : α} (hs : s.ncard = 2) (ha : a ∈ s) :
    ∃ c, c ≠ a ∧ ∀ v, v ∈ s ↔ v = a ∨ v = c := by
  obtain ⟨p, q, hpq, rfl⟩ := Set.ncard_eq_two.mp hs
  rcases ha with rfl | ha
  · exact ⟨q, hpq.symm, by simp⟩
  · rw [Set.mem_singleton_iff] at ha; subst ha
    exact ⟨p, hpq, by simp [or_comm]⟩

lemma neighbors_iff {G : SimpleGraph (ι → Bool)} (hG : IsHamCycle G) (u : ι → Bool) :
    ∃ a b, a ≠ b ∧ ∀ v, G.Adj u v ↔ v = a ∨ v = b := by
  obtain ⟨a, b, hab, hs⟩ := Set.ncard_eq_two.mp (hG.ncard_neighborSet u)
  exact ⟨a, b, hab, fun v => by rw [← mem_neighborSet, hs]; simp⟩

lemma ncard_of_iff {α : Type*} {s : Set α} {p q : α} (hpq : p ≠ q)
    (h : ∀ v, v ∈ s ↔ v = p ∨ v = q) : s.ncard = 2 := by
  have : s = {p, q} := Set.ext fun v => by rw [h]; simp
  rw [this, Set.ncard_pair hpq]

theorem lift_ncard (hA : ∀ k, IsHamCycle (A k)) (hyA : ∀ k, (A k).Adj (y (k - 1)) (y k))
    (x : ι ⊕ Fin 3 → Bool) : ((lift A y).neighborSet x).ncard = 2 := by
  obtain ⟨k, hk⟩ := gray_surjective (R x)
  have hyne : y k ≠ y (k - 1) := (hyA k).ne.symm
  have hg1 : gray k ≠ gray (k + 1) := gray_ne_succ k
  have hg2 : gray k ≠ gray (k - 1) := fun h => gray_ne_succ (k - 1) (by simpa using h.symm)
  have key : ∀ x', x' ∈ (lift A y).neighborSet x ↔ _ := fun x' => by
    rw [mem_neighborSet, lift_adj_iff hk.symm]
  by_cases h1 : L x = y k
  · obtain ⟨c, hc, hcs⟩ := exists_other ((hA k).ncard_neighborSet (y k))
      (show y (k - 1) ∈ (A k).neighborSet (y k) from (hyA k).symm)
    refine ncard_of_iff (p := pair c (gray k)) (q := pair (y k) (gray (k + 1)))
      (fun h => hg1 (pair_eq_pair.mp h).2) fun x' => ?_
    rw [key, eq_pair_iff, eq_pair_iff, h1]
    have := hcs (L x')
    rw [mem_neighborSet] at this
    rw [this]; simp only [ne_eq, Sym2.eq_iff]
    grind
  by_cases h2 : L x = y (k - 1)
  · obtain ⟨c, hc, hcs⟩ := exists_other ((hA k).ncard_neighborSet (y (k - 1)))
      (show y k ∈ (A k).neighborSet (y (k - 1)) from hyA k)
    refine ncard_of_iff (p := pair c (gray k)) (q := pair (y (k - 1)) (gray (k - 1)))
      (fun h => hg2 (pair_eq_pair.mp h).2) fun x' => ?_
    rw [key, eq_pair_iff, eq_pair_iff, h2]
    have := hcs (L x')
    rw [mem_neighborSet] at this
    rw [this]; simp only [ne_eq, Sym2.eq_iff]
    grind
  · obtain ⟨a, b, hab, hn⟩ := neighbors_iff (hA k) (L x)
    refine ncard_of_iff (p := pair a (gray k)) (q := pair b (gray k))
      (fun h => hab (pair_eq_pair.mp h).1) fun x' => ?_
    rw [key, eq_pair_iff, eq_pair_iff, hn]; simp only [ne_eq, Sym2.eq_iff]
    grind

/-- Each path `A k − y(k-1) y k` is connected. -/
lemma path_connected (hA : ∀ k, IsHamCycle (A k)) (hyA : ∀ k, (A k).Adj (y (k - 1)) (y k))
    (k : ZMod 8) : (path A y k).Connected := by
  apply (hA k).connected.preconnected.connected_deleteEdges_of_not_isBridge
  rw [isBridge_iff, not_not]
  exact IsCycles.reachable_deleteEdges (hyA k)
    (fun v _ => (hA k).ncard_neighborSet v)

/-- The copy of the path `k` inside the lift. -/
def copyHom (k : ZMod 8) : path A y k →g lift A y where
  toFun u := pair u (gray k)
  map_rel' {u u'} h := Or.inl ⟨rfl, k, rfl, h⟩

theorem lift_connected (hA : ∀ k, IsHamCycle (A k)) (hyA : ∀ k, (A k).Adj (y (k - 1)) (y k)) :
    (lift A y).Connected := by
  have within : ∀ k u u', (lift A y).Reachable (pair u (gray k)) (pair u' (gray k)) :=
    fun k u u' => ((path_connected hA hyA k).preconnected u u').map (copyHom k)
  have cross : ∀ k : ZMod 8, (lift A y).Adj (pair (y k) (gray k)) (pair (y k) (gray (k + 1))) :=
    fun k => Or.inr ⟨rfl, k, rfl, Or.inl ⟨rfl, rfl⟩⟩
  have base : ∀ n : ℕ, ∀ u, (lift A y).Reachable (pair (y 0) (gray 0)) (pair u (gray (n : ZMod 8))) := by
    intro n
    induction n with
    | zero => intro u; simpa using within 0 (y 0) u
    | succ n ih =>
      intro u
      refine ((ih (y n)).trans (cross n).reachable).trans ?_
      simpa using within ((n : ZMod 8) + 1) (y n) u
  haveI : Nonempty (ι ⊕ Fin 3 → Bool) := ⟨pair (y 0) (gray 0)⟩
  refine Connected.mk fun x x' => ?_
  have hall : ∀ x, (lift A y).Reachable (pair (y 0) (gray 0)) x := fun x => by
    obtain ⟨k, hk⟩ := gray_surjective (R x)
    have := base k.val (L x)
    rwa [ZMod.natCast_zmod_val, hk, pair_L_R] at this
  exact (hall x).symm.trans (hall x')

theorem lift_isHamCycle (hA : ∀ k, IsHamCycle (A k)) (hyA : ∀ k, (A k).Adj (y (k - 1)) (y k)) :
    IsHamCycle (lift A y) :=
  ⟨lift_ncard hA hyA, lift_connected hA hyA⟩

end Hypercube
