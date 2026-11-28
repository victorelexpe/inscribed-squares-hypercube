import Lifting.Main
import Lifting.Relabel
import Lifting.Data.Q8
import Lifting.Data.Q9
import Lifting.Data.Q10

/-!
# Square-free Hamiltonian cycles of `Q_n` for every `n ≥ 8`

`Q_n` is the hypercube on `Fin n → Bool`.
-/

namespace Hypercube

/-- The lifting theorem, for `Q_n` with coordinates `Fin n`. -/
def BasePair.liftFin {n : ℕ} (P : BasePair (Fin n)) : BasePair (Fin (n + 3)) :=
  P.lifted.relabel finSumFinEquiv

theorem nonempty_basePair : ∀ n, 8 ≤ n → Nonempty (BasePair (Fin n))
  | 8, _ => ⟨Data.basePair8⟩
  | 9, _ => ⟨Data.basePair9⟩
  | 10, _ => ⟨Data.basePair10⟩
  | m + 11, _ => by
      obtain ⟨P⟩ := nonempty_basePair (m + 8) (by omega)
      exact ⟨P.liftFin⟩

/-- **Main theorem (`n ≥ 8`).** For every `n ≥ 8`, the hypercube `Q_n` has a square-free
Hamiltonian cycle. -/
theorem exists_squareFree_hamCycle (n : ℕ) (hn : 8 ≤ n) :
    ∃ H : SimpleGraph (Fin n → Bool), IsSquareFreeHamCycle H := by
  obtain ⟨P⟩ := nonempty_basePair n hn
  exact ⟨P.C, P.hC⟩

open SimpleGraph in
/-- `IsHamCycle` agrees with Mathlib's notion: such a subgraph carries a closed walk that is a
Hamiltonian cycle in the sense of `SimpleGraph.Walk.IsHamiltonianCycle`. -/
theorem IsHamCycle.exists_walk {V : Type*} [Finite V] [DecidableEq V] {H : SimpleGraph V} (h : IsHamCycle H)
    (v : V) : ∃ p : H.Walk v v, p.IsHamiltonianCycle := by
  have hcyc : H.IsCycles := fun w _ => h.ncard_neighborSet w
  have hne : (H.neighborSet v).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by rw [h.ncard_neighborSet]; norm_num)
  obtain ⟨p, hp, hverts⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := H.connectedComponentMk v) rfl hne
  refine ⟨p, Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support.mpr ⟨hp, fun w => ?_⟩⟩
  have : w ∈ p.toSubgraph.verts := by
    rw [hverts, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact (h.connected.preconnected v w).symm
  simpa [Walk.verts_toSubgraph] using this

open SimpleGraph in
/-- **Main theorem (`n ≥ 8`), in Mathlib's language.** For every `n ≥ 8` the hypercube
`Q_n` has a Hamiltonian cycle (a closed walk, `Walk.IsHamiltonianCycle`) whose edges contain
no opposite pair of a 2-face: there are no `u` and `i ≠ j` with both
`u, u ⊕ eᵢ` and `u ⊕ eⱼ, u ⊕ eⱼ ⊕ eᵢ` among its edges. -/
theorem exists_squareFree_hamiltonianCycle (n : ℕ) (hn : 8 ≤ n) :
    ∃ (v : Fin n → Bool) (p : (cube (Fin n)).Walk v v), p.IsHamiltonianCycle ∧
      ¬ ∃ u i j, i ≠ j ∧ s(u, flip u i) ∈ p.edges ∧ s(flip u j, flip (flip u j) i) ∈ p.edges := by
  obtain ⟨H, hH⟩ := exists_squareFree_hamCycle n hn
  let v : Fin n → Bool := fun _ => false
  obtain ⟨q, hq⟩ := hH.ham.exists_walk v
  refine ⟨v, q.mapLe hH.le_cube, ?_, ?_⟩
  · rw [Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support] at hq ⊢
    exact ⟨hq.1.mapLe hH.le_cube, fun w => by simpa [Walk.support_mapLe_eq_support] using hq.2 w⟩
  · rintro ⟨u, i, j, hij, h1, h2⟩
    rw [Walk.edges_mapLe_eq_edges] at h1 h2
    exact hH.square_free ⟨u, i, j, hij, q.adj_of_mem_edges h1, q.adj_of_mem_edges h2⟩

end Hypercube
