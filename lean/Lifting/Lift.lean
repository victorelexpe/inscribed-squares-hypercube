import Lifting.Gray

/-!
# The lifting construction

Vertices of `Q_{n+3}` are functions `ι ⊕ Fin 3 → Bool`; `L x` is the `Q_n` part and
`R x` the `Q₃` part.  Given cycles `A k` of `Q_n` (`k : ZMod 8`) and vertices `y k`
with `y (k-1) y k ∈ A k`, `lift A y` is the union of the paths
`(A k − y(k-1) y k) × {gray k}` and the crossing edges `(y k, gray k)(y k, gray (k+1))`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Hypercube

open SimpleGraph

variable {ι : Type*} [DecidableEq ι]

/-- The `Q_n` part of a vertex of `Q_{n+3}`. -/
def L (x : ι ⊕ Fin 3 → Bool) : ι → Bool := fun i => x (Sum.inl i)
/-- The `Q₃` part of a vertex of `Q_{n+3}`. -/
def R (x : ι ⊕ Fin 3 → Bool) : Fin 3 → Bool := fun b => x (Sum.inr b)
/-- The vertex with parts `u` and `g`. -/
def pair (u : ι → Bool) (g : Fin 3 → Bool) : ι ⊕ Fin 3 → Bool := Sum.elim u g

@[simp] lemma L_pair (u : ι → Bool) (g) : L (pair u g) = u := rfl
@[simp] lemma R_pair (u : ι → Bool) (g) : R (pair u g) = g := rfl
@[simp] lemma pair_L_R (x : ι ⊕ Fin 3 → Bool) : pair (L x) (R x) = x := by
  funext a; cases a <;> rfl

lemma ext_LR {x x' : ι ⊕ Fin 3 → Bool} (h1 : L x = L x') (h2 : R x = R x') : x = x' := by
  rw [← pair_L_R x, ← pair_L_R x', h1, h2]

lemma pair_eq_pair {u u' : ι → Bool} {g g'} : pair u g = pair u' g' ↔ u = u' ∧ g = g' :=
  ⟨fun h => ⟨congrArg L h, congrArg R h⟩, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩

@[simp] lemma L_flip_inl (x : ι ⊕ Fin 3 → Bool) (i : ι) :
    L (flip x (Sum.inl i)) = flip (L x) i := by
  funext j
  by_cases h : j = i
  · subst h; simp [L]
  · simp [L, flip_apply_ne _ h, flip_apply_ne _ (fun e => h (Sum.inl_injective e))]

@[simp] lemma R_flip_inl (x : ι ⊕ Fin 3 → Bool) (i : ι) : R (flip x (Sum.inl i)) = R x := by
  funext b; exact flip_apply_ne _ (by simp)

@[simp] lemma L_flip_inr (x : ι ⊕ Fin 3 → Bool) (b : Fin 3) : L (flip x (Sum.inr b)) = L x := by
  funext i; exact flip_apply_ne _ (by simp)

@[simp] lemma R_flip_inr (x : ι ⊕ Fin 3 → Bool) (b : Fin 3) :
    R (flip x (Sum.inr b)) = flip (R x) b := by
  funext c
  by_cases h : c = b
  · subst h; simp [R]
  · simp [R, flip_apply_ne _ h, flip_apply_ne _ (fun e => h (Sum.inr_injective e))]

variable (A : ZMod 8 → SimpleGraph (ι → Bool)) (y : ZMod 8 → (ι → Bool))

/-- The path `A k − y(k-1) y k`. -/
def path (k : ZMod 8) : SimpleGraph (ι → Bool) := (A k).deleteEdges {s(y (k - 1), y k)}

/-- The lifted cycle. -/
def lift : SimpleGraph (ι ⊕ Fin 3 → Bool) where
  Adj x x' := (R x = R x' ∧ ∃ k, R x = gray k ∧ (path A y k).Adj (L x) (L x')) ∨
              (L x = L x' ∧ ∃ k, L x = y k ∧ IsGrayEdge k (R x) (R x'))
  symm := ⟨fun x x' => by
    rintro (⟨h, k, hk, ha⟩ | ⟨h, k, hk, hg⟩)
    · exact Or.inl ⟨h.symm, k, h ▸ hk, ha.symm⟩
    · exact Or.inr ⟨h.symm, k, h ▸ hk, hg.symm⟩⟩
  loopless := ⟨fun x => by
    rintro (⟨-, k, -, ha⟩ | ⟨-, k, -, hg⟩)
    · exact ha.ne rfl
    · rcases hg with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact gray_ne_succ k (by rw [← h1, ← h2])⟩

variable {A y}

/-- Neighbours of a vertex in copy `k`. -/
lemma lift_adj_iff {x x' : ι ⊕ Fin 3 → Bool} {k : ZMod 8} (hx : R x = gray k) :
    (lift A y).Adj x x' ↔
      (R x' = gray k ∧ (A k).Adj (L x) (L x') ∧ s(L x, L x') ≠ s(y (k - 1), y k)) ∨
      (L x' = L x ∧ ((L x = y k ∧ R x' = gray (k + 1)) ∨
                     (L x = y (k - 1) ∧ R x' = gray (k - 1)))) := by
  constructor
  · rintro (⟨h, m, hm, ha⟩ | ⟨h, m, hm, hg⟩)
    · have : m = k := gray_injective (hm.symm.trans hx)
      subst this
      simp only [path, deleteEdges_adj, Set.mem_singleton_iff] at ha
      exact Or.inl ⟨h ▸ hx, ha⟩
    · refine Or.inr ⟨h.symm, ?_⟩
      rcases hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : m = k := gray_injective (h1.symm.trans hx)
        subst this; exact Or.inl ⟨hm, h2⟩
      · have : m + 1 = k := gray_injective (h2.symm.trans hx)
        subst this; exact Or.inr ⟨by simpa using hm, by simpa using h1⟩
  · rintro (⟨h1, ha, hne⟩ | ⟨h1, (⟨h2, h3⟩ | ⟨h2, h3⟩)⟩)
    · refine Or.inl ⟨hx.trans h1.symm, k, hx, ?_⟩
      simp only [path, deleteEdges_adj, Set.mem_singleton_iff]
      exact ⟨ha, hne⟩
    · exact Or.inr ⟨h1.symm, k, h2, Or.inl ⟨hx, h3⟩⟩
    · refine Or.inr ⟨h1.symm, k - 1, h2, Or.inr ⟨h3, by simpa using hx⟩⟩

/-! ### The lift is a subgraph of the hypercube -/

lemma lift_le_cube (hA : ∀ k, A k ≤ cube ι) : lift A y ≤ cube (ι ⊕ Fin 3) := by
  intro x x' h
  rcases h with ⟨h, k, -, ha⟩ | ⟨h, k, -, hg⟩
  · obtain ⟨i, hi⟩ := hA k (deleteEdges_adj.mp ha).1
    exact ⟨Sum.inl i, ext_LR (by simp [hi]) (by simp [h])⟩
  · obtain ⟨i, hi⟩ := gray_succ k
    rcases hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨Sum.inr i, ext_LR (by simp [h]) (by simp [h1, h2, hi])⟩
    · exact ⟨Sum.inr i, ext_LR (by simp [h]) (by simp [h1, h2, hi])⟩

/-! ### Square-freeness -/

lemma lift_adj_flip_inl {x : ι ⊕ Fin 3 → Bool} {i : ι}
    (h : (lift A y).Adj x (flip x (Sum.inl i))) :
    ∃ k, R x = gray k ∧ (A k).Adj (L x) (flip (L x) i) := by
  rcases h with ⟨-, k, hk, ha⟩ | ⟨h, -⟩
  · exact ⟨k, hk, by simpa using (deleteEdges_adj.mp ha).1⟩
  · exact absurd (by simpa using h.symm) (flip_ne (L x) i)

lemma lift_adj_flip_inr {x : ι ⊕ Fin 3 → Bool} {b : Fin 3}
    (h : (lift A y).Adj x (flip x (Sum.inr b))) :
    ∃ k, L x = y k ∧ IsGrayEdge k (R x) (flip (R x) b) := by
  rcases h with ⟨h, -⟩ | ⟨-, k, hk, hg⟩
  · exact absurd (by simpa using h.symm) (flip_ne (R x) b)
  · exact ⟨k, hk, by simpa using hg⟩

lemma lift_squareFree (hsq : ∀ k, ¬ HasSquare (A k))
    (hpar : ∀ m m' : ZMod 8, m.val % 2 ≠ m'.val % 2 → Disjoint (A m) (A m'))
    (hy : Function.Injective y) : ¬ HasSquare (lift A y) := by
  rintro ⟨x, a, b, hab, h1, h2⟩
  rcases a with i | i <;> rcases b with j | j
  · -- both directions in `Q_n`: a square of `A k`
    obtain ⟨k, hk, ha1⟩ := lift_adj_flip_inl h1
    obtain ⟨k', hk', ha2⟩ := lift_adj_flip_inl h2
    simp only [R_flip_inl, L_flip_inl] at hk' ha2
    have : k' = k := gray_injective (hk'.symm.trans hk)
    subst this
    exact hsq k' ⟨L x, i, j, fun e => hab (congrArg _ e), ha1, ha2⟩
  · -- one direction in `Q_n`, one in `Q₃`: the edge lies in copies of different parity
    obtain ⟨k, hk, ha1⟩ := lift_adj_flip_inl h1
    obtain ⟨k', hk', ha2⟩ := lift_adj_flip_inl h2
    simp only [R_flip_inr, L_flip_inr] at hk' ha2
    exact disjoint_left.mp (hpar k k' (gray_parity k k' j (by rw [← hk', hk]))) _ _ ha1 ha2
  · -- crossing edges at `u` and `u ⊕ eⱼ` between the same two copies
    obtain ⟨k, hk, hg1⟩ := lift_adj_flip_inr h1
    obtain ⟨k', hk', hg2⟩ := lift_adj_flip_inr h2
    simp only [R_flip_inl, L_flip_inl] at hk' hg2
    have : k' = k := IsGrayEdge.unique _ _ _ _ hg2 hg1
    subst this
    exact flip_ne (L x) j (hk'.trans hk.symm)
  · -- both directions in `Q₃`: two crossing edges at the same vertex
    obtain ⟨k, hk, hg1⟩ := lift_adj_flip_inr h1
    obtain ⟨k', hk', hg2⟩ := lift_adj_flip_inr h2
    simp only [R_flip_inr, L_flip_inr] at hk' hg2
    have : k' = k := hy (hk'.symm.trans hk)
    subst this
    exact not_isGrayEdge_opposite k' (R x) i j (fun e => hab (congrArg _ e)) hg1 hg2

/-! ### Edge-disjointness -/

lemma lift_disjoint {B : ZMod 8 → SimpleGraph (ι → Bool)} {z : ZMod 8 → (ι → Bool)}
    (hAB : ∀ k, Disjoint (A k) (B k)) (hyz : ∀ k, y k ≠ z k) :
    Disjoint (lift A y) (lift B z) := by
  rw [disjoint_left]
  rintro x x' (⟨h, k, hk, ha⟩ | ⟨h, k, hk, hg⟩) (⟨h', k', hk', hb⟩ | ⟨h', k', hk', hg'⟩)
  · have : k' = k := gray_injective (hk'.symm.trans hk)
    subst this
    exact disjoint_left.mp (hAB k') _ _ (deleteEdges_adj.mp ha).1 (deleteEdges_adj.mp hb).1
  · rcases hg' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact gray_ne_succ k' (by rw [← h1, ← h2, h])
  · rcases hg with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact gray_ne_succ k (by rw [← h1, ← h2, h'])
  · have : k' = k := IsGrayEdge.unique _ _ _ _ hg' hg
    subst this
    exact hyz k' (hk.symm.trans hk')

end Hypercube
