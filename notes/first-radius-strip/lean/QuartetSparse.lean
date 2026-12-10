import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

namespace WangSorting.QuartetSparse

open Finset

/-- Coefficient of `q^i / (1-q)^4` at radius `r`. -/
def shiftedKernel (r i : ℕ) : ℤ :=
  if i ≤ r then ((r - i + 3).choose 3 : ℤ) else 0

/-- The size-`p-3` sorted branch at residual radius `4-e`. -/
def sortedThird (e : ℕ) : ℤ := -shiftedKernel (4 - e) 3

/-- The size-`p-2` sorted branch at residual radius `3-e`. -/
def sortedSecond (p e : ℕ) : ℤ :=
  (2 * (p : ℤ) - 4) * shiftedKernel (3 - e) 3
    - shiftedKernel (3 - e) 2 - shiftedKernel (3 - e) 4

/-- The size-`p-1` sorted branch at residual radius `2-e`. -/
def sortedFirst (p e : ℕ) : ℤ :=
  (2 * (p : ℤ) - 4) *
      (shiftedKernel (2 - e) 2 + 2 * shiftedKernel (2 - e) 3 + shiftedKernel (2 - e) 4)
    - (p : ℤ) * (2 * (p : ℤ) - 3) * shiftedKernel (2 - e) 3

/-- At the first radius strip, every nonempty sorted branch drops out except
these three same-color branches with at most one extra site. -/
theorem first_strip_sorted_kernels (p e : ℕ) :
    sortedThird e = (if e = 0 then -4 else if e = 1 then -1 else 0) ∧
    sortedSecond p e = (if e = 0 then 2 * (p : ℤ) - 8 else if e = 1 then -1 else 0) ∧
    sortedFirst p e = (if e = 0 then 2 * (p : ℤ) - 4 else 0) := by
  cases e with
  | zero =>
    norm_num [sortedThird, sortedSecond, sortedFirst, shiftedKernel]
    ring
  | succ e =>
    cases e with
    | zero => norm_num [sortedThird, sortedSecond, sortedFirst, shiftedKernel]
    | succ e =>
      have h₃ : ¬ 3 ≤ 2 - e := by omega
      have h₂ : ¬ 2 ≤ 1 - e := by omega
      have h₄ : ¬ 3 ≤ 1 - e := by omega
      have h₅ : ¬ 4 ≤ 1 - e := by omega
      simp [sortedThird, sortedSecond, sortedFirst, shiftedKernel, h₃, h₂, h₄, h₅]

/-- The two finite-set counts used at excess zero and one. At excess one the
chosen length-two run is distinguished from the subset of unit runs. -/
theorem first_strip_low_excess_counts {α : Type*} [DecidableEq α]
    (units doubles : Finset α) (k : ℕ) :
    #(units.powersetCard k) = units.card.choose k ∧
      #(doubles ×ˢ units.powersetCard k) = doubles.card * units.card.choose k := by
  simp [card_powersetCard]

/-- Count the possibilities at fixed excess `e` in a homogeneous selected
subset, when only excess zero and one are possible. `j` is the number omitted. -/
def homogeneousCount (p h t j e : ℕ) : ℤ :=
  if h ≤ j + e then
    (if e = 0 then 1 else (t : ℤ)) * ((p - 1 - h).choose (j + e - h) : ℤ)
  else 0

/-- The nonempty sorted correction after the first-strip radii have been
substituted into the three homogeneous branches. -/
def sortedCorrection (p h t : ℕ) : ℤ :=
  (2 * (p : ℤ) - 4) * homogeneousCount p h t 0 0
    + (2 * (p : ℤ) - 8) * homogeneousCount p h t 1 0 - homogeneousCount p h t 1 1
    - 4 * homogeneousCount p h t 2 0 - homogeneousCount p h t 2 1

theorem first_strip_sorted_correction (p h t : ℕ) (hp : 4 ≤ p) (hh : h ≤ p - 1) (ht : t ≤ h) :
    sortedCorrection p h t =
      if h = 0 then -2 * (p : ℤ)
      else if h = 1 then -2 * (p : ℤ) - (t : ℤ) * ((p - 1).choose 2 : ℤ)
      else if h = 2 then -4 - (t : ℤ) * ((p : ℤ) - 2)
      else if h = 3 then -(t : ℤ) else 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hp
  have hchoose (n : ℕ) : ((n + 3).choose 2 : ℤ) = ((n + 2).choose 2 : ℤ) + ((n : ℤ) + 2) := by
    rw [Nat.choose_succ_succ]
    simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_ofNat]
    ring
  have hbinom (n : ℕ) : 2 * ((n + 3).choose 2 : ℤ) = ((n : ℤ) + 3) * ((n : ℤ) + 2) := by
    induction n with
    | zero => norm_num [Nat.choose]
    | succ n =>
      rw [show n + 1 + 3 = (n + 3) + 1 by omega, Nat.choose_succ_succ]
      simp only [Nat.succ_eq_add_one, Nat.choose_one_right, Nat.cast_add, Nat.cast_ofNat]
      change 2 * ((n : ℤ) + 3 + ((n + 3).choose 2 : ℤ)) =
        ((n : ℤ) + 1 + 3) * ((n : ℤ) + 1 + 2)
      linarith
  rw [Nat.add_comm 4 n] at hh ⊢
  rcases h with _ | _ | _ | _ | h
  · have hzero : t = 0 := by omega
    subst t
    norm_num [sortedCorrection, homogeneousCount, show n + 4 - 1 = n + 3 by omega]
    linarith [hbinom n]
  · norm_num [sortedCorrection, homogeneousCount, show n + 4 - 1 - 1 = n + 2 by omega]
    rw [hchoose]
    ring
  · norm_num [sortedCorrection, homogeneousCount, show n + 4 - 1 - 2 = n + 1 by omega]
    ring
  · norm_num [sortedCorrection, homogeneousCount]
  · have hlarge : ¬ h + 1 + 1 + 1 + 1 ≤ 3 := by omega
    have hlarge₂ : ¬ h + 1 + 1 + 1 + 1 ≤ 2 := by omega
    have hlarge₁ : ¬ h + 1 + 1 + 1 + 1 ≤ 1 := by omega
    have hlarge₀ : ¬ h + 1 + 1 + 1 + 1 ≤ 0 := by omega
    have hnot₂ : h + 1 + 1 + 1 + 1 ≠ 2 := by omega
    have hnot₃ : h + 1 + 1 + 1 + 1 ≠ 3 := by omega
    norm_num [sortedCorrection, homogeneousCount, hlarge, hlarge₂, hlarge₁, hlarge₀, hnot₂, hnot₃]

/-- Three times the complete sorted increment. Scaling keeps the expression
integral without a division in the generic polynomial argument. -/
def scaledSortedIncrement (p h t : ℕ) : ℤ :=
  (p : ℤ) * (2 * (p : ℤ) ^ 2 + 1) + 3 * sortedCorrection p h t

private theorem choose_two_succ_cast (n : ℕ) :
    ((n + 1).choose 2 : ℤ) = (n.choose 2 : ℤ) + n := by
  rw [Nat.choose_succ_succ]
  simp [add_comm]

/-- The sorted increment has zero fourth finite difference throughout the
whole first strip, with arbitrary numbers and lengths of nonunit peers. -/
theorem first_strip_sorted_fourth_difference (p h t : ℕ) (hp : 4 ≤ p) (hh : h ≤ p - 1) (ht : t ≤ h) :
    scaledSortedIncrement (p + 4) h t - 4 * scaledSortedIncrement (p + 3) h t
      + 6 * scaledSortedIncrement (p + 2) h t - 4 * scaledSortedIncrement (p + 1) h t
      + scaledSortedIncrement p h t = 0 := by
  simp only [scaledSortedIncrement,
    first_strip_sorted_correction (p + 4) h t (by omega) (by omega) ht,
    first_strip_sorted_correction (p + 3) h t (by omega) (by omega) ht,
    first_strip_sorted_correction (p + 2) h t (by omega) (by omega) ht,
    first_strip_sorted_correction (p + 1) h t (by omega) (by omega) ht,
    first_strip_sorted_correction p h t hp hh ht]
  split_ifs <;> push_cast <;> try (ring; done)
  rw [show p + 3 = p - 1 + 1 + 1 + 1 + 1 by omega,
      show p + 2 = p - 1 + 1 + 1 + 1 by omega,
      show p + 1 = p - 1 + 1 + 1 by omega]
  conv in (p.choose 2 : ℤ) => rw [show p = p - 1 + 1 by omega]
  simp only [choose_two_succ_cast, Nat.cast_add, Nat.cast_one]
  ring

end WangSorting.QuartetSparse
