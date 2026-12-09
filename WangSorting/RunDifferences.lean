import Mathlib.Tactic
import Mathlib.Algebra.Group.ForwardDiff

namespace WangSorting.RunDifferences

variable {R : Type*} [CommRing R]

/-- Transfer from the previous candidate bit (row) to the current candidate
    bit (column), with change weight `t` and mismatch weight `q`. -/
def transfer (bit : Bool) (t q : R) : Matrix (Fin 2) (Fin 2) R :=
  if bit then !![q, t; t*q, 1] else !![1, t*q; t, q]

/-- The characteristic equation after collecting its mismatch-weight factor. -/
theorem transfer_difference (bit : Bool) (t q : R) :
    let X := transfer bit t q
    X * (X - 1) = q • (X - (1 - t^2) • 1) := by
  dsimp only
  ext i j
  cases bit <;> fin_cases i <;> fin_cases j <;>
    simp [transfer, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring

/-- The order-`s` forward difference in the run length contains a factor `q^s`
    once the starting length `L` is at least `s`. Both bits have the same factor. -/
theorem run_difference_power (bit : Bool) (t q : R) (L s : Nat) (hs : s ≤ L) :
    let X := transfer bit t q
    X^L * (X-1)^s = q^s • (X^(L-s) * (X - (1-t^2) • 1)^s) := by
  let X := transfer bit t q
  change X^L * (X-1)^s = q^s • (X^(L-s) * (X - (1-t^2) • 1)^s)
  have hc : Commute X (X - 1) := by simp [Commute, SemiconjBy, mul_sub, sub_mul]
  have hd := transfer_difference bit t q
  change X * (X-1) = q • (X - (1-t^2) • 1) at hd
  calc
    X^L * (X-1)^s = X^(L-s) * (X^s * (X-1)^s) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hs]
    _ = X^(L-s) * (X * (X-1))^s := by rw [hc.mul_pow]
    _ = q^s • (X^(L-s) * (X - (1-t^2) • 1)^s) := by rw [hd, smul_pow, mul_smul_comm]

/-- Actual iterated unit-step forward differences of the run transfer sequence. -/
theorem run_forward_difference (bit : Bool) (t q : R) (L s : Nat) (hs : s ≤ L) :
    let X := transfer bit t q
    ((fwdDiff (1:Nat))^[s] (fun m : Nat => X^m)) L =
      q^s • (X^(L-s) * (X - (1-t^2) • 1)^s) := by
  let X := transfer bit t q
  have hf (j l : Nat) : ((fwdDiff (1:Nat))^[j] (fun m : Nat => X^m)) l = X^l * (X-1)^j := by
    induction j generalizing l with
    | zero => simp
    | succ j ih =>
      simp only [Function.iterate_succ_apply', fwdDiff, ih, pow_succ X, ← sub_mul,
        pow_succ' (X-1)]
      rw [← mul_assoc, mul_sub, mul_one]
  exact (hf s L).trans (run_difference_power bit t q L s hs)

/-- Residual between the four-change increment and the two-change polynomial. -/
def slopeResidual (q : R) (A B : Nat → R) (L : Nat) : R :=
  (1-q) * fwdDiff 1 B L - q * A L

/-- Under the recurrences for the exact two- and four-change trace gaps,
    the error in the slope identity is divisible by the `L`-th power of `q`. -/
theorem slope_residual_power (q : R) (A B : Nat → R)
    (ha : ∀ l, fwdDiff 1 A (l+1) = q * fwdDiff 1 A l)
    (hb : ∀ l, fwdDiff 1 B (l+1) = q * fwdDiff 1 B l + q * A l) (L : Nat) :
    slopeResidual q A B L = q^L * (slopeResidual q A B 0 - (L:R) * fwdDiff 1 A 0) := by
  have hA (l : Nat) : fwdDiff 1 A l = q^l * fwdDiff 1 A 0 := by
    induction l with
    | zero => simp
    | succ l ih => rw [ha, ih, pow_succ]; ring
  have hR (l : Nat) : slopeResidual q A B (l+1) =
      q * slopeResidual q A B l - q * fwdDiff 1 A l := by
    unfold slopeResidual
    rw [hb l]
    simp only [fwdDiff]
    ring
  induction L with
  | zero => simp
  | succ L ih => rw [hR, ih, hA L, pow_succ, Nat.cast_succ]; ring

end WangSorting.RunDifferences
