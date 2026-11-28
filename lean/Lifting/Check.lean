import Lifting.Basic

/-!
# Kernel-checkable tests on encoded data

A sequence of `N = 2^n` vertices of `Q_n` is stored as one natural number: entry `t` is
bits `t*n … t*n+n-1` (`get`).  The tests below are Boolean functions using only
`Nat` arithmetic, so the kernel evaluates them quickly (`decide +kernel`).
-/

namespace Hypercube.Check

/-- Entry `t` of a table of `n`-bit fields. -/
def get (n X t : ℕ) : ℕ := (X >>> (t * n)) % 2 ^ n

/-- `∀ i < m, f i`. -/
def allBelow : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | m + 1, f => allBelow m f && f m

lemma allBelow_iff {m : ℕ} {f : ℕ → Bool} : allBelow m f = true ↔ ∀ i < m, f i = true := by
  induction m with
  | zero => simp [allBelow]
  | succ m ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h, hm⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      exacts [h i hi, hm]
    · intro h; exact ⟨fun i hi => h i (by omega), h m (by omega)⟩

/-- `∃ i < m, f i`. -/
def anyBelow (m : ℕ) (f : ℕ → Bool) : Bool := !allBelow m (fun i => !f i)

lemma anyBelow_iff {m : ℕ} {f : ℕ → Bool} : anyBelow m f = true ↔ ∃ i < m, f i = true := by
  simp only [anyBelow, Bool.not_eq_true', ← Bool.not_eq_true, allBelow_iff]
  push_neg; simp

variable (n : ℕ)

/-- `c` (with inverse table `p`) is a cyclic sequence through all of `Q_n`:
`p (c t) = t`, consecutive entries differ in one bit. -/
def isCycle (c p : ℕ) : Bool :=
  allBelow (2 ^ n) fun t =>
    get n p (get n c t) == t &&
    anyBelow n fun i => get n c ((t + 1) % 2 ^ n) == (get n c t ^^^ 2 ^ i)

/-- `{a, b}` is an edge of the cycle `c` (inverse table `p`). -/
def isEdge (c p a b : ℕ) : Bool :=
  get n c ((get n p a + 1) % 2 ^ n) == b || get n c ((get n p b + 1) % 2 ^ n) == a

/-- No inscribed square: for every edge `ab` and direction `j` of a 2-face containing it,
the opposite edge `a⊕eⱼ, b⊕eⱼ` is not an edge. -/
def squareFree (c p : ℕ) : Bool :=
  allBelow (2 ^ n) fun t =>
    let a := get n c t
    let b := get n c ((t + 1) % 2 ^ n)
    allBelow n fun j => b == (a ^^^ 2 ^ j) || !isEdge n c p (a ^^^ 2 ^ j) (b ^^^ 2 ^ j)

/-- No edge of `c` is an edge of `d`. -/
def edgeDisjoint (c d pd : ℕ) : Bool :=
  allBelow (2 ^ n) fun t => !isEdge n d pd (get n c t) (get n c ((t + 1) % 2 ^ n))

end Hypercube.Check
