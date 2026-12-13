import Mathlib.Tactic

/-!
Numerical parameters in the joint coefficient proof.

This module proves the arithmetic and a conditional induction principle.
Its predicate may quantify over all lists, flags and weight sequences of
the indicated sizes. The transfer identities, positivity of their terms,
preservation of the consecutive block of flags, and the weight argument
are obligations of an application of the principle, not hypotheses built
into the arithmetic.
-/

namespace WangSorting.JointRanks

/-- The rank is `r - d`. Writing the equation without natural subtraction
prevents an invalid state with `r < d` from satisfying the definition. -/
structure Valid (δ e d c r : ℕ) : Prop where
  positive : 1 ≤ δ
  parity : d % 2 = 0
  rank : r + c = d + 2 * e + δ
  cap : c ≤ e + δ / 2

/-- Order, parity and surplus parameter after extracting a term with
`b` scalar factors in the terminal expansion. -/
def halfOrder (e b : ℕ) := (e - b) / 2
def residue (e b : ℕ) := (e - b) % 2
def nextDelta (δ e b : ℕ) := (δ - δ / 2) + residue e b

variable {δ e d c r : ℕ}

theorem sizes (v : Valid δ e d c r) :
    d + e + 1 ≤ r ∧ c ≤ r ∧ d ≤ r - c ∧
    r - d = 2 * e + δ - c ∧ e + (δ - δ / 2) ≤ r - d := by
  rcases v with ⟨_, _, _, _⟩
  omega

theorem zero_dimension (v : Valid δ e d c r) (hd : d = 0) :
    e < r + c := by
  rcases v with ⟨_, _, _, _⟩
  omega

theorem positive_dimension (v : Valid δ e d c r) (hd : d ≠ 0) :
    2 ≤ d := by
  have := v.parity
  omega

/-- At least four unflagged slots remain. Contiguity of the flags
is a separate combinatorial invariant. -/
theorem available (v : Valid δ e d c r) (hd : 2 ≤ d)
    (hc : c < e + δ / 2) :
    d + 2 ≤ r - c ∧ 4 ≤ r - c ∧ 4 ≤ r := by
  rcases v with ⟨_, _, _, _⟩
  omega

theorem merge (v : Valid δ e d c r) (hc : c < e + δ / 2) :
    Valid δ e d (c + 1) (r - 1) := by
  rcases v with ⟨_, _, _, _⟩
  constructor <;> omega

theorem lower_dimension (v : Valid δ e d c r) (hd : 2 ≤ d) :
    Valid δ e (d - 2) c (r - 2) := by
  rcases v with ⟨_, _, _, _⟩
  constructor <;> omega

theorem plain (v : Valid δ e d c r) (he : 0 < e)
    (hc : c < e + δ / 2) :
    Valid δ (e - 1) d c (r - 2) := by
  rcases v with ⟨_, _, _, _⟩
  constructor <;> omega

theorem mixed (v : Valid δ e d c r) (he : 0 < e) (hf : 0 < c) :
    Valid δ (e - 1) d (c - 1) (r - 1) := by
  rcases v with ⟨_, _, _, _⟩
  constructor <;> omega

/-- The exponent of the terminal prefactor is zero or minus one. -/
theorem terminal_sizes (v : Valid δ e d c r) (hc : c = e + δ / 2) :
    r - d = e + (δ - δ / 2) ∧
    r - c = d + δ % 2 ∧
    (d : ℤ) - ((r - c : ℕ) : ℤ) = -((δ % 2 : ℕ) : ℤ) := by
  rcases v with ⟨_, _, _, _⟩
  omega

theorem terminal_split (v : Valid δ e d c r) (hc : c = e + δ / 2)
    (he : 0 < e) (b : ℕ) (hb : b ≤ e) :
    e - b = 2 * halfOrder e b + residue e b ∧
    residue e b ≤ 1 ∧ halfOrder e b < e ∧
    1 ≤ nextDelta δ e b ∧
    d + 1 ≤ r - b ∧
    r - b - d = 2 * halfOrder e b + nextDelta δ e b ∧
    halfOrder e b + (r - b) < e + r := by
  rcases v with ⟨_, _, _, _⟩
  unfold nextDelta halfOrder residue
  omega

theorem terminal_child (v : Valid δ e d c r) (hc : c = e + δ / 2)
    (b : ℕ) (hb : b ≤ e) :
    Valid (nextDelta δ e b) (halfOrder e b) d 0 (r - b) := by
  rcases v with ⟨_, _, _, _⟩
  unfold nextDelta halfOrder residue
  constructor <;> omega

/-- The induction uses just the sum of the order and the number of slots. -/
theorem local_decrease (v : Valid δ e d c r) (he : 0 < e)
    (hd : 2 ≤ d) (hc : c < e + δ / 2) :
    e + (r - 1) < e + r ∧ e + (r - 2) < e + r ∧
    (e - 1) + (r - 2) < e + r ∧ (e - 1) + (r - 1) < e + r := by
  have := available v hd hc
  omega

/-- Integer index calculations for the merge, dimension reduction, plain
order reduction, mixed order reduction and terminal scalar factors.
The variable `s` is the sum of the lengths of the deleted slots. -/
theorem indices (n m b l k s : ℤ) :
    (b - 1) + ((n - b) - (m - 1)) = n - m ∧
    2 * b + ((n - 2 * b) - m) = n - m ∧
    2 * b + (l - 1) + (k - 1) + ((n - 2 * b - l - k) - (m - 2)) = n - m ∧
    2 * b + (k - 1) + ((n - 2 * b - k) - (m - 1)) = n - m ∧
    (s - b) + ((n - s) - (m - b)) = n - m := by
  omega

theorem initial (e d : ℕ) (hd : d % 2 = 0) :
    Valid 4 e d 0 (d + 2 * e + 4) := by
  constructor <;> omega

theorem initial_index (n e : ℤ) :
    (n - (2 * e + 4)) + 2 * (e + 1) = n - 2 := by
  omega

/-- A conditional induction principle. The two mixed orientations use
the same child parameters. The terminal hypotheses range over permissible
sizes of a subset of unflagged slots, after truncating at order `e`. -/
theorem joint_induction (P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (base_order : ∀ δ d c r, Valid δ 0 d c r → P δ 0 d c r)
    (base_dimension : ∀ δ e c r, Valid δ e 0 c r → P δ e 0 c r)
    (fold_step : ∀ δ e d c r, Valid δ e d c r → 0 < e → 2 ≤ d →
      c = e + δ / 2 →
      (∀ b, b ≤ e → b ≤ r - c →
        P (nextDelta δ e b) (halfOrder e b) d 0 (r - b)) →
      P δ e d c r)
    (pair_step : ∀ δ e d c r, Valid δ e d c r → 0 < e → 2 ≤ d →
      c < e + δ / 2 → 4 ≤ r - c →
      P δ e d (c + 1) (r - 1) →
      P δ e (d - 2) c (r - 2) →
      P δ (e - 1) d c (r - 2) →
      (0 < c → P δ (e - 1) d (c - 1) (r - 1)) →
      P δ e d c r) :
    ∀ δ e d c r, Valid δ e d c r → P δ e d c r := by
  suffices aux : ∀ q δ e d c r, e + r ≤ q → Valid δ e d c r → P δ e d c r by
    intro δ e d c r v
    exact aux (e + r) δ e d c r (le_refl _) v
  intro q
  induction q with
  | zero =>
    intro δ e d c r _ v
    have := sizes v
    omega
  | succ q ih =>
    intro δ e d c r hq v
    by_cases he : e = 0
    · subst e
      exact base_order δ d c r v
    by_cases hd : d = 0
    · subst d
      exact base_dimension δ e c r v
    have he' : 0 < e := by omega
    have hd' := positive_dimension v hd
    rcases lt_or_eq_of_le v.cap with hc | hc
    · have hav := available v hd' hc
      have hdec := local_decrease v he' hd' hc
      apply pair_step δ e d c r v he' hd' hc hav.2.1
      · exact ih _ _ _ _ _ (by omega) (merge v hc)
      · exact ih _ _ _ _ _ (by omega) (lower_dimension v hd')
      · exact ih _ _ _ _ _ (by omega) (plain v he' hc)
      · intro hf
        exact ih _ _ _ _ _ (by omega) (mixed v he' hf)
    · apply fold_step δ e d c r v he' hd' hc
      intro b hb _
      have hdec := terminal_split v hc he' b hb
      exact ih _ _ _ _ _ (by omega) (terminal_child v hc b hb)

#print axioms sizes
#print axioms zero_dimension
#print axioms positive_dimension
#print axioms available
#print axioms merge
#print axioms lower_dimension
#print axioms plain
#print axioms mixed
#print axioms terminal_sizes
#print axioms terminal_split
#print axioms terminal_child
#print axioms local_decrease
#print axioms indices
#print axioms initial
#print axioms initial_index
#print axioms joint_induction

end WangSorting.JointRanks
