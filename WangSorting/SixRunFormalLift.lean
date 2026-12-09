import WangSorting.SixRunFormalNeutral
import WangSorting.SixRunFormalRestore

namespace WangSorting.SixRunFormal

open Finset WangSorting.SixRun WangSorting.RunDifferences
variable {R : Type*} [CommRing R]

theorem neutral_step (q t : R) (bit : Bool) (n : Nat) :
    neutral bit t q (n+2) = (1+q) • neutral bit t q (n+1) - q • neutral bit t q n := by
  unfold neutral
  rw [show n+2+1=(n+1)+2 by omega, interval_step q (n+1), interval_step q n]
  module

theorem power_step (q t : R) (bit : Bool) (n : Nat) :
    (transfer bit t q)^(n+2+1) = (1+q) • (transfer bit t q)^(n+1+1) +
      (q*(t^2-1)) • (transfer bit t q)^(n+1) := by
  let M := transfer bit t q
  have h2 : M^2 = (1+q) • M + (q*(t^2-1)) • 1 := by
    simpa [M,fundamental] using power_fundamental bit t q 1
  change M^(n+2+1) = (1+q) • M^(n+1+1) + (q*(t^2-1)) • M^(n+1)
  rw [show n+2+1=(n+1)+2 by omega,pow_add,h2,mul_add,Matrix.mul_smul,Matrix.mul_smul,
    mul_one,← pow_succ]

/-- One true power as the neutral power plus a sum of shorter true powers. The
coefficient of a shorter power is one shifted positive interval times t squared. -/
theorem power_restore (q t : R) (bit : Bool) (n : Nat) :
    (transfer bit t q)^(n+1+1) = neutral bit t q (n+1) +
      (q*t^2) • correction q (fun i => (transfer bit t q)^(i+1)) n := by
  refine restore_coordinate q t (fun i => (transfer bit t q)^(i+1)) (neutral bit t q) ?_ ?_ ?_ ?_ n
  · simp [neutral,interval]
  · rw [power_fundamental]; simp [fundamental, neutral, interval]
  · exact power_step q t bit
  · exact neutral_step q t bit

/-- Lift any homogeneous property through one transfer coordinate, assuming it is
closed under addition and under the centered shifted-interval restoration kernel. -/
theorem promote_coordinate (q t : R) (bit : Bool) (N : Nat) (F : Mat R →ₗ[R] R)
    (P : Nat → R → Prop) (zero : ∀ n, P n 0)
    (add : ∀ n a b, P n a → P n b → P n (a+b))
    (shift : ∀ n h a, P n a → P (n+h+2) ((q*t^2*interval q (h+1))*a))
    (seeds : ∀ i, P (N+i) (F (neutral bit t q i))) (g : Nat) :
    P (N+g) (F ((transfer bit t q)^(g+1))) := by
  induction g using Nat.strong_induction_on with
  | h g ih =>
    cases g with
    | zero => simpa [neutral,interval] using seeds 0
    | succ n =>
      rw [power_restore, map_add, map_smul, correction, map_sum, smul_sum]
      apply add _ _ _ (seeds (n+1))
      refine Finset.sum_induction _ (fun z => P (N+(n+1)) z) (add _) (zero _) ?_
      intro i hi
      have hi' := mem_range.mp hi
      have small := ih i (by omega)
      have hh := shift (N+i) (n-i-1) _ small
      rw [show N+i+(n-i-1)+2 = N+(n+1) by omega, show n-i-1+1=n-i by omega] at hh
      simpa [map_smul, smul_eq_mul, mul_assoc] using hh

end WangSorting.SixRunFormal
