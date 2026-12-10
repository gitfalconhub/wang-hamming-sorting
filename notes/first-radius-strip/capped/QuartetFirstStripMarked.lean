import Mathlib.Tactic

namespace WangSorting.QuartetFirstStripMarked

private def chooseTwo (x : ℚ) : ℚ :=
  x * (x - 1) / 2

private def sortedLower (p : ℚ) : ℚ :=
  p * (2 * p^2 + 1) / 3 - 2 * p - chooseTwo (p - 1)

private def alternatingUpper (p : ℚ) : ℚ :=
  let x := p - 4
  20 * (3 * p - 5) +
    14 * (1 + 3 * x + 3 * chooseTwo x) +
    18 * (3 + 3 * x + chooseTwo x)

/-- The sorted lower bound exceeds the remaining alternating allowance. -/
theorem reserve_first_strip (p : ℚ) (hp : 42 ≤ p) :
    alternatingUpper p < sortedLower p := by
  have identity :
      sortedLower p - alternatingUpper p =
        (4 * (p - 42)^3 + 321 * (p - 42)^2 + 6479 * (p - 42) + 1116) / 6 := by
    unfold sortedLower alternatingUpper chooseTwo
    ring
  apply sub_pos.mp
  rw [identity]
  have nonnegative : 0 ≤ p - 42 := by linarith
  positivity

/-- Increasing any of the other boundary factors at degree one preserves
the right and left residual-three deficit bounds. -/
theorem boundary_increment (a1 a2 a3 b1 b2 : ℚ)
    (hb1 : 0 ≤ b1) (hb2 : 1 ≤ b2) :
    1 + (a1 + 1) - (a3 + b2) ≤ 1 + a1 - a3 ∧
    1 + (a1 + 1) - (a2 + b1) - (a3 + b2) ≤ 1 + a1 - a2 - a3 := by
  constructor <;> linarith

/-- The incoming endpoint extension or the distinct shell pays the residual
right charge when it supplies three freely usable choices. -/
theorem shell_pays_right_deficit (a1 a3 credit : ℚ)
    (hgap : 1 + a1 - a3 ≤ 3) (hcredit : 3 ≤ credit) :
    1 + a1 - a3 ≤ credit := hgap.trans hcredit

/-- At least 16 half-runs leave enough independent shell destinations. -/
theorem independent_charge_le_shell (p : ℚ) (hp : 16 ≤ p) :
    20 / (p - 9) ≤ 3 := by
  have positive : 0 < p - 9 := by linarith
  apply (div_le_iff₀ positive).2
  linarith

#print axioms reserve_first_strip
#print axioms independent_charge_le_shell
#print axioms boundary_increment
#print axioms shell_pays_right_deficit

end WangSorting.QuartetFirstStripMarked
