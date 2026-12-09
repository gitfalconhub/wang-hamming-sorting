import WangSorting.SixRunFormal

namespace WangSorting.SixRunFormal

open WangSorting.RunDifferences WangSorting.SixRun
variable {R : Type*} [CommRing R]

theorem interval_succ_left (q : R) (n : Nat) : interval q (n+1) = 1+q*interval q n := by
  induction n with
  | zero => simp [interval]
  | succ n ih =>
    change interval q (n+1) + q^(n+1) = 1+q*(interval q n + q^n)
    rw [ih, pow_succ]
    ring

theorem pow_via_interval (q : R) (n : Nat) : q^n = 1-(1-q)*interval q n := by
  induction n with
  | zero => simp [interval]
  | succ n ih =>
    rw [pow_succ, interval]
    linear_combination ih

/-- The length-sum interval as a bilinear expression in its two individual intervals. -/
theorem interval_combine (q : R) (a b : Nat) :
    interval q (a+b) = interval q a + interval q b + (q-1)*interval q a*interval q b := by
  induction b with
  | zero => simp [interval]
  | succ b ih =>
    change interval q (a+b) + q^(a+b) = interval q a + (interval q b + q^b) +
      (q-1)*interval q a*(interval q b + q^b)
    rw [ih, pow_add, pow_via_interval q a]
    ring

/-- The neutral interpolation of an individual run, agreeing with both length-one
and length-two genuine powers while satisfying the neutral recurrence. -/
def neutral (bit : Bool) (t q : R) (g : Nat) : Mat R :=
  interval q (g+1) • transfer bit t q + (q*(t^2-1)*interval q g) • 1

/-- Coefficient of the second change power in the normalized neutral trace gap. -/
def neutralTwo (q : R) (a b c d e f : Nat) : R :=
  let A := fun j => interval q (j+1)
  let B := fun j => q*interval q j
  (1+q)^2 * (fourTerms (A a) (A b) (A c) (A d) (A e) (A f) (B a) (B b) (B c) (B d) (B e) (B f) -
    (1+q)*fiveTerms (A a) (A b) (A c) (A d) (A e) (A f) (B a) (B b) (B c) (B d) (B e) (B f) +
    (1+4*q+q^2)*(A a*A b*A c*A d*A e*A f))

/-- The six interval products with a combined interval on the two neighbor sites. -/
def neighborTerms (q : R) (a b c d e f : Nat) : R :=
  interval q a*interval q ((f+1)+(b+1))*interval q (c+1)*interval q (d+1)*interval q (e+1) +
  interval q b*interval q ((a+1)+(c+1))*interval q (d+1)*interval q (e+1)*interval q (f+1) +
  interval q c*interval q ((b+1)+(d+1))*interval q (a+1)*interval q (e+1)*interval q (f+1) +
  interval q d*interval q ((c+1)+(e+1))*interval q (a+1)*interval q (b+1)*interval q (f+1) +
  interval q e*interval q ((d+1)+(f+1))*interval q (a+1)*interval q (b+1)*interval q (c+1) +
  interval q f*interval q ((e+1)+(a+1))*interval q (b+1)*interval q (c+1)*interval q (d+1)

def neutralFour (q : R) (a b c d e f : Nat) : R :=
  let A := fun j => interval q (j+1)
  interval q 2 * interval q 4 * (A a*A b*A c*A d*A e*A f) +
    q * interval q 2 ^ 2 * neighborTerms q a b c d e f

def neutralSix (q : R) (a b c d e f : Nat) : R :=
  let A := fun j => interval q (j+1)
  let B := fun j => interval q j
  q^2 * interval q 2 ^ 2 *
    fourTerms (A a) (A b) (A c) (A d) (A e) (A f) (B a) (B b) (B c) (B d) (B e) (B f)

/-- The normalized neutral trace has only degrees two, four and six. The latter
two coefficients are explicit sums of shifted interval products. -/
theorem neutral_decomposition (t q : R) (a b c d e f : Nat) :
    traceGap (neutral true t q a) (neutral false t q b) (neutral true t q c)
      (neutral false t q d) (neutral true t q e) (neutral false t q f) =
    (1-t^2)*(1-q)^2*
      (t^2*neutralTwo q a b c d e f + t^4*neutralFour q a b c d e f +
        t^6*neutralSix q a b c d e f) := by
  unfold neutral
  rw [show false = !true by decide, six_affine_trace]
  dsimp only [neutralTwo,neutralFour,neutralSix,neighborTerms,fourTerms,fiveTerms]
  simp only [interval_combine q (_+1) (_+1), interval_succ_left q _, show interval q 0 = 0 by rfl]
  ring

end WangSorting.SixRunFormal
