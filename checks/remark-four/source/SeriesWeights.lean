import LaurentSign
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse

/-! Coefficient extraction for a weighted series and the terminal substitution.
The proof at odd deficit uses finite adjacent differences, so the endpoint
coefficient is included without a division by the auxiliary variable. -/
noncomputable section
namespace Wang.SeriesWeights

open PowerSeries WangSorting.JointWeights
variable {R : Type*} [CommRing R]

def arg (z : R) : PowerSeries R := PowerSeries.mk (fun _ => z-1)

def stretch (p : PowerSeries R) : PowerSeries R :=
  PowerSeries.expand 2 (by decide) p

theorem stretch_coeff (p : PowerSeries R) (i : ℕ) :
    coeff i (stretch p) = if i % 2 = 0 then coeff (i/2) p else 0 := by
  simp only [stretch, coeff_expand, Nat.dvd_iff_mod_eq_zero]

theorem X_zero (p : PowerSeries R) : coeff 0 (X*p) = 0 := by
  rw [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul]

theorem const_arg (z : R) : constantCoeff (arg z) = z-1 := by
  rw [← coeff_zero_eq_constantCoeff, arg, coeff_mk]

theorem arg_fold (z : R) : arg z = (1+X)*stretch (arg z) := by
  ext i
  rw [add_mul, one_mul, map_add]
  cases i with
  | zero => rw [X_zero, add_zero, stretch_coeff, if_pos rfl]
  | succ i =>
    rw [coeff_succ_X_mul, stretch_coeff, stretch_coeff]
    by_cases hi : i % 2 = 0
    · rw [if_neg (show (i+1) % 2 ≠ 0 by omega), if_pos hi, zero_add]
      simp only [arg, coeff_mk]
    · rw [if_pos (show (i+1) % 2 = 0 by omega), if_neg hi, add_zero]
      simp only [arg, coeff_mk]

def takeW (W : ℕ → R) (e : ℕ) (p : PowerSeries R) : R :=
  conv W (fun i => coeff i p) e

theorem take_add (W : ℕ → R) (e : ℕ) (p q : PowerSeries R) :
    takeW W e (p+q) = takeW W e p + takeW W e q := by
  simp only [takeW, conv, map_add, mul_add, Finset.sum_add_distrib]

theorem take_C (W : ℕ → R) (e : ℕ) (c : R) (p : PowerSeries R) :
    takeW W e (C c*p) = c* takeW W e p := by
  unfold takeW conv
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [coeff_C_mul, mul_left_comm]

theorem take_X (W : ℕ → R) (e : ℕ) (p : PowerSeries R) :
    takeW W (e+1) (X*p) = takeW W e p := by
  unfold takeW conv
  rw [Finset.sum_range_succ']
  simp only [coeff_succ_X_mul, Nat.succ_sub_succ_eq_sub, X_zero, mul_zero, add_zero]

theorem take_X_zero (W : ℕ → R) (p : PowerSeries R) :
    takeW W 0 (X*p) = 0 := by
  simp only [takeW, conv, Nat.zero_add, Finset.sum_range_one, X_zero, mul_zero]

theorem take_stretch (W : ℕ → R) (h ε : ℕ) (p : PowerSeries R) (he : ε ≤ 1) :
    takeW W (2*h+ε) (stretch p) = takeW (fun j => W (2*j+ε)) h p := by
  have hd : (fun i => coeff i (stretch p)) = double (fun i => coeff i p) :=
    funext (stretch_coeff p)
  unfold takeW
  rw [hd, stride_conv W _ h ε he]

theorem take_alt (W : ℕ → R) (e : ℕ) (p : PowerSeries R) :
    takeW (alt W) e ((1+X)*p) = takeW W e p := by
  rw [add_mul, one_mul, take_add]
  cases e with
  | zero =>
    rw [take_X_zero, add_zero]
    simp only [takeW, conv, Nat.zero_add, Finset.sum_range_one, Nat.sub_zero, alt]
  | succ e =>
    rw [take_X]
    unfold takeW conv
    rw [Finset.sum_range_succ _ (e+1), Finset.sum_range_succ _ (e+1),
      add_right_comm, ← Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.mp hi
      rw [← add_mul, show e+1-i=e-i+1 by omega, alt_succ]
    · simp only [Nat.sub_self, alt]

#print axioms arg_fold
#print axioms const_arg
#print axioms take_add
#print axioms take_C
#print axioms take_X
#print axioms take_X_zero
#print axioms take_stretch
#print axioms take_alt
end Wang.SeriesWeights
