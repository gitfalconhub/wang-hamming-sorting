import WangSorting.RunDifferences
import WangSorting.SixRunAlgebra

namespace WangSorting.SixRunFormal

open WangSorting.RunDifferences WangSorting.SixRun
variable {R : Type*} [CommRing R]

/-- Run-polynomial sequence with the actual cyclic-change weight. -/
def fundamental (t q : R) : Nat → R
  | 0 => 0
  | 1 => 1
  | n+2 => (1+q)*fundamental t q (n+1) + q*(t^2-1)*fundamental t q n

/-- The exact matrix power at every positive run length. -/
theorem power_fundamental (bit : Bool) (t q : R) (n : Nat) :
    (transfer bit t q)^(n+1) =
      fundamental t q (n+1) • transfer bit t q +
      (q*(t^2-1)*fundamental t q n) • 1 := by
  let M := transfer bit t q
  have h : M*M = (1+q) • M + (q*(t^2-1)) • 1 := by
    have h0 := transfer_difference bit t q
    change M*(M-1) = q • (M-(1-t^2) • 1) at h0
    simp only [mul_sub, mul_one, smul_sub, smul_smul] at h0
    rw [← sub_eq_zero] at h0 ⊢
    calc
      _ = M*M - M - (q • M - (q*(1-t^2)) • 1) := by module
      _ = 0 := by simpa only [mul_sub, mul_one] using h0
  change M^(n+1) = fundamental t q (n+1) • M + (q*(t^2-1)*fundamental t q n) • 1
  induction n with
  | zero => simp [fundamental]
  | succ n ih =>
    rw [pow_succ, ih]
    simp only [add_mul, Matrix.smul_mul, one_mul, h, smul_add, smul_smul, fundamental]
    module

/-- At zero change weight the fundamental polynomials are ordinary intervals. -/
theorem fundamental_zero (q : R) (n : Nat) : fundamental 0 q n = interval q n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [fundamental,interval]
  | one => simp [fundamental,interval]
  | more n ih ih' =>
    rw [fundamental, ih', ih]
    simp only [zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_sub, mul_neg, mul_one]
    simp only [interval, pow_succ]
    ring

end WangSorting.SixRunFormal
