import Mathlib.Tactic

namespace WangSorting.SixRun

variable {R : Type*} [CommRing R]

/-- The generating polynomial of an interval of length n. -/
def interval (y : R) : Nat → R
  | 0 => 0
  | n+1 => interval y n + y^n

private theorem power_from_interval (y : R) (n : Nat) :
    y^n = 1 - (1-y)*interval y n := by
  induction n with
  | zero => simp [interval]
  | succ n ih =>
    rw [pow_succ, interval]
    linear_combination ih

private theorem split_interval (y : R) (a b : Nat) :
    interval y (a+b) = interval y a + y^a*interval y b := by
  induction b with
  | zero => simp [interval]
  | succ b ih =>
    rw [Nat.add_succ, interval, ih, interval, pow_add]
    ring

/-- The cutoff-four commutator coefficient for one of six run positions has
    a decomposition into three nonnegative pairs of shifted interval products. -/
theorem positive_coefficient (y : R) (v p q r w : Nat) :
    (1+y^p)*interval y (v+q)*interval y r*interval y w +
    (1+y^r)*interval y (q+w)*interval y v*interval y p -
    (1-y)^2*interval y v*interval y p*interval y q*interval y r*interval y w =
    (1+y^q)*interval y (p+r)*interval y v*interval y w +
    (y^p+y^v)*interval y q*interval y r*interval y w +
    (y^r+y^w)*interval y q*interval y p*interval y v := by
  rw [split_interval, split_interval, split_interval]
  simp only [power_from_interval y p, power_from_interval y q, power_from_interval y r,
    power_from_interval y v, power_from_interval y w]
  ring

end WangSorting.SixRun
