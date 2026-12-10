import Mathlib.Tactic

namespace WangSorting.QuartetNextLayer

private def emptyCredit (a : ℚ) : ℚ :=
  a * (2 * a^2 + 1) / 3

private def twoLongDebt (k : ℚ) : ℚ :=
  max (2 + 28 / k) (5 + 16 / k)

private def fullDebt (k : ℚ) : ℚ :=
  k * (18 + 36 / k) + (3 * k * (k-1) / 2) * twoLongDebt k

/-- For at least six gaps, the empty term covers all possible local deficits
at the smallest relevant radius. -/
theorem reserve_large (k : ℚ) (hk : 6 ≤ k) :
    fullDebt k ≤ emptyCredit (k+3) := by
  have positive : 0 < k := by linarith
  have compare : 2+28/k ≤ 5+16/k := by
    have small : 12 / k ≤ 3 := (div_le_iff₀ positive).2 (by linarith)
    have split : 28 / k = 16 / k + 12 / k := by ring
    rw [split]
    linarith
  have identity :
      emptyCredit (k+3) - fullDebt k = (k-6)*(4*k^2+15*k-7)/6 := by
    unfold emptyCredit fullDebt twoLongDebt
    rw [max_eq_right compare]
    field_simp
    ring
  apply sub_nonneg.mp
  rw [identity]
  apply div_nonneg _ (by norm_num)
  apply mul_nonneg (by linarith)
  nlinarith

/-- Four small gap counts are covered by the empty term one radius later. -/
theorem reserve_small_later (k : ℕ) (lower : 2 ≤ k) (upper : k ≤ 5) :
    fullDebt (k : ℚ) ≤ emptyCredit ((k : ℚ)+4) := by
  interval_cases k <;> norm_num [fullDebt, twoLongDebt, emptyCredit, max_def]

/-- At the earlier radius there is at most one exceptional destination. Its
extra allowance is included in this exact reserve calculation. -/
theorem reserve_small_earlier (k : ℕ) (lower : 2 ≤ k) (upper : k ≤ 5) :
    (k : ℚ) * (8 + 18 / k) + (3 * (k : ℚ) * (k-1) / 2) * 5 + (10 + 18 / k) ≤
      emptyCredit ((k : ℚ)+3) ∧
    twoLongDebt (k : ℚ) - 5 ≤ 10 + 18 / k := by
  interval_cases k <;> norm_num [twoLongDebt, emptyCredit, max_def]

/-- When the first strip has exactly as many units as a negative subset has
peers, the ordinary empty-term reserve covers all charges. -/
theorem reserve_first_strip (k : ℚ) (hk : 4 ≤ k) :
    k*(8+18/k) + 15*k*(k-1)/2 ≤ emptyCredit (k+2) := by
  have positive : 0 < k := by linarith
  have identity :
      emptyCredit (k+2) - (k*(8+18/k) + 15*k*(k-1)/2) =
        (4*(k-4)^3+27*(k-4)^2+71*(k-4)+36)/6 := by
    unfold emptyCredit
    field_simp
    ring
  apply sub_nonneg.mp
  rw [identity]
  have nonnegative : 0 ≤ k-4 := by linarith
  positivity

/-- The two smaller first-strip gap counts use the bound on the number of
all-unit recipients. -/
theorem reserve_first_strip_small (k : ℕ) (lower : 2 ≤ k) (upper : k ≤ 3) :
    8*(k : ℚ)+9*k*(k-1)/2+18 ≤ emptyCredit ((k : ℚ)+2) := by
  interval_cases k <;> norm_num [emptyCredit]

/-- In the first strip with one extra unit, the cubic empty credit eventually
exceeds the quadratic total of all possible local deficits. -/
theorem reserve_extra_unit (k : ℚ) (hk : 21 ≤ k) :
    15*k^2+69*k-24 < emptyCredit (k+2) := by
  have identity :
      emptyCredit (k+2)-(15*k^2+69*k-24) =
        (4*(k-21)^3+186*(k-21)^2+2156*(k-21)+474)/6 := by
    unfold emptyCredit
    ring
  apply sub_pos.mp
  rw [identity]
  have nonnegative : 0 ≤ k-21 := by linarith
  positivity

#print axioms reserve_large
#print axioms reserve_small_later
#print axioms reserve_small_earlier
#print axioms reserve_first_strip
#print axioms reserve_first_strip_small
#print axioms reserve_extra_unit

end WangSorting.QuartetNextLayer
