import RunLift

/-! The mixed trace difference at two designated boundaries.
All identities hold over an arbitrary commutative ring. -/

namespace WangSorting.MixedTrace

open WangSorting.BlockPolynomials WangSorting.RunLift

variable {R : Type*} [CommRing R]

/-- Conjugation by the matrix swapping state 0 with state 1. -/
def flip (x : M R) : M R := ⟨x.s,x.r,x.q,x.p⟩

theorem flip_mul (x y : M R) : flip (mul x y) = mul (flip x) (flip y) := by
  simp only [flip,mul]
  congr 1 <;> ring

theorem flip_step (color : Bool) (t z : R) :
    flip (step color t z) = step (!color) t z := by
  cases color <;> simp [flip,step]

theorem flip_rp (color : Bool) (t z : R) (n : ℕ) :
    flip (rp color t z n) = rp (!color) t z n := by
  induction n with
  | zero => simp [rp,flip,unitM]
  | succ n ih => rw [rp,rp,flip_mul,flip_step,ih]

theorem trace_comm (x y : M R) : tr (mul x y) = tr (mul y x) := by
  simp only [tr,mul]
  ring

/-- Writing A and B for the zero and one steps, AB-zI=tFJ and BA-zI=tJF.
In the first and third trace terms the final A can be cycled to the front.
This version keeps the intervening matrix y arbitrary. -/
theorem regular_aux (t z : R) (x y : M R) :
    tr (mul (mul (mul (step true t z) x) (step true t z))
      (mul (step false t z) (mul y (step false t z)))) -
    z * tr (mul (mul x (step true t z)) (mul (step false t z) y)) -
    z * tr (mul (mul (step true t z) x) (mul y (step false t z))) +
    z^2 * tr (mul x y) =
    t^2 * tr (mul (mul (mul (F t z) (flip x)) (F t z)) y) := by
  simp only [tr,mul,step,flip,F,Bool.false_eq_true,↓reduceIte]
  ring

/-- Ordinary tail of s zero steps. -/
theorem regular (t z : R) (x : M R) (s : ℕ) :
    tr (mul (mul (mul (step true t z) x) (step true t z)) (rp false t z (s+2))) -
    z * tr (mul (mul x (step true t z)) (rp false t z (s+1))) -
    z * tr (mul (mul (step true t z) x) (rp false t z (s+1))) +
    z^2 * tr (mul x (rp false t z s)) =
    t^2 * tr (mul (mul (mul (F t z) (flip x)) (F t z)) (rp false t z s)) := by
  have h : mul (rp false t z s) (step false t z) = rp false t z (s+1) := by
    rw [rp_add]
    simp only [rp,mul_unit]
  have he := regular_aux t z x (rp false t z s)
  rw [h] at he
  simpa only [rp] using he

/-- When the interior ends in a zero, the second factor is again AB-zI,
which leaves the flipped matrix G on the right. -/
theorem balanced (t z : R) (x : M R) :
    tr (mul (mul (mul (mul (step true t z) x) (step false t z))
      (step true t z)) (step false t z)) -
    z * tr (mul (mul x (step false t z)) (step true t z)) -
    z * tr (mul (mul (step true t z) x) (step false t z)) +
    z^2 * tr x =
    t^2 * tr (mul (mul (F t z) (flip x)) (G t z)) := by
  simp only [tr,mul,step,flip,F,G,Bool.false_eq_true,↓reduceIte]
  ring

end WangSorting.MixedTrace
