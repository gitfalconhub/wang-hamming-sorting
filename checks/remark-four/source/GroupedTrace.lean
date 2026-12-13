import WordEncoding
import MatrixStep
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
The grouped trace is affine in the mixed trace.  The two coefficients
are built from the common trace and determinant by ring operations.
The map lemmas allow the same recurrence to be evaluated first in a
polynomial ring and then in any of its specializations.
-/

namespace Wang.GroupedTrace

open Wang.TraceSpecialization Wang.WordEncoding Wang.MatrixStep

variable {S T : Type*} [CommRing S] [CommRing T]

/-- Coefficient of X in the reduction of X^n modulo X² - rX + p. -/
def scale (r p : S) : ℕ → S
  | 0 => 0
  | 1 => 1
  | n + 2 => r * scale r p (n + 1) - p * scale r p n

/-- Constant coefficient in the same reduction, including X^0 = 1. -/
def offset (r p : S) : ℕ → S
  | 0 => 1
  | n + 1 => -(p * scale r p n)

theorem scale_succ (r p : S) (n : ℕ) :
    scale r p (n + 1) = r * scale r p n + offset r p n := by
  cases n with
  | zero => simp [scale, offset]
  | succ n => simp only [scale, offset, sub_eq_add_neg]

theorem offset_succ (r p : S) (n : ℕ) :
    offset r p (n + 1) = -(p * scale r p n) := by
  rw [offset]

theorem power_reduce (A : Mat₂ S) {r p : S}
    (hA : Matrix.trace A = r) (hp : Matrix.det A = p) (n : ℕ) :
    A ^ n = scale r p n • A + offset r p n • (1 : Mat₂ S) := by
  induction n with
  | zero => simp [scale, offset]
  | succ n ih =>
    rw [pow_succ, ih, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul,
      Wang.MatrixStep.square A hA hp, scale_succ, offset_succ]
    simp only [smul_sub, smul_smul, add_smul, neg_smul]
    rw [mul_comm (scale r p n) r, mul_comm (scale r p n) p]
    abel

/-- Bilinear expansion, with B before A to match the order of the blocks. -/
theorem trace_affine_product (A B : Mat₂ S) (x y u v : S) :
    Matrix.trace ((x • B + y • (1 : Mat₂ S)) * (u • A + v • (1 : Mat₂ S))) =
      x * v * Matrix.trace B + y * u * Matrix.trace A + 2 * y * v +
      x * u * Matrix.trace (A * B) := by
  simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, Matrix.one_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

def intercept (r p : S) (a b : ℕ) : S :=
  scale r p a * offset r p b * r + offset r p a * scale r p b * r +
  2 * offset r p a * offset r p b

def slope (r p : S) (a b : ℕ) : S := scale r p a * scale r p b

/-- The only dependence on the mixed trace w is the term slope * w.
Either or both blocks may be empty. -/
theorem grouped_trace (A B : Mat₂ S) {r p : S}
    (hA : Matrix.trace A = r) (hB : Matrix.trace B = r)
    (hpA : Matrix.det A = p) (hpB : Matrix.det B = p) (a b : ℕ) :
    Matrix.trace (word A B (List.replicate a true ++ List.replicate b false)) =
      intercept r p a b + slope r p a b * Matrix.trace (A * B) := by
  have hw : word A B (List.replicate a true ++ List.replicate b false) =
      B ^ a * A ^ b := by
    simp [word_append, word_replicate]
  unfold intercept slope
  rw [hw, power_reduce B hB hpB a, power_reduce A hA hpA b,
    trace_affine_product, hA, hB]

theorem map_coefficients (φ : S →+* T) (r p : S) (n : ℕ) :
    φ (scale r p n) = scale (φ r) (φ p) n ∧
    φ (offset r p n) = offset (φ r) (φ p) n := by
  induction n with
  | zero => simp [scale, offset]
  | succ n ih =>
    constructor
    · rw [scale_succ, scale_succ, map_add, map_mul, ih.1, ih.2]
    · rw [offset_succ, offset_succ, map_neg, map_mul, ih.1]

theorem map_intercept (φ : S →+* T) (r p : S) (a b : ℕ) :
    φ (intercept r p a b) = intercept (φ r) (φ p) a b := by
  simp [intercept, (map_coefficients φ r p a).1, (map_coefficients φ r p a).2,
    (map_coefficients φ r p b).1, (map_coefficients φ r p b).2]
  rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]

theorem map_slope (φ : S →+* T) (r p : S) (a b : ℕ) :
    φ (slope r p a b) = slope (φ r) (φ p) a b := by
  simp [slope, (map_coefficients φ r p a).1, (map_coefficients φ r p b).1]

#print axioms power_reduce
#print axioms grouped_trace
#print axioms map_intercept
#print axioms map_slope

end Wang.GroupedTrace
