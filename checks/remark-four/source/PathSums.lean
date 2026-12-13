import PathFormula
import Mathlib.Algebra.Polynomial.Expand

/-! Cumulative extraction at both variables. Outer X counts the changes
of a closed path. Inner X counts mismatches. The interpretation as the
original cardinality is a separate combinatorial step. -/
noncomputable section
namespace Wang.PathSums
open Polynomial Finset Wang.UniversalGap Wang.PathFormula Wang.JointTrace Wang.TraceRebuild
variable {S : Type*} [CommRing S]

def upto (P : Polynomial S) (k : ℕ) := ∑ i ∈ range (k+1), P.coeff i

theorem upto_sub (P Q : Polynomial S) (k : ℕ) :
    upto (P-Q) k = upto P k - upto Q k := by
  simp only [upto, coeff_sub, sum_sub_distrib]

theorem telescope (P : Polynomial S) (k : ℕ) : upto ((1-X)*P) k = P.coeff k := by
  induction k with
  | zero => simp [upto]
  | succ k ih =>
    unfold upto at *
    rw [sum_range_succ, ih, sub_mul, one_mul, coeff_sub, coeff_X_mul]
    abel

theorem even_coeff (F : Polynomial S) (b : ℕ) :
    (change S F).coeff (2*b) = F.coeff b := by
  exact coeff_expand_mul' (by decide : 0 < 2) F b

theorem closed_coeff (F : Polynomial S) (b : ℕ) :
    ((1+X)*change S F).coeff (2*b) = F.coeff b := by
  rw [add_mul, one_mul, coeff_add, even_coeff]
  suffices hh : (X * change S F).coeff (2*b) = 0 by rw [hh, add_zero]
  cases b with
  | zero => simp
  | succ b =>
    rw [show 2*(b+1)=2*b+1+1 by omega, coeff_X_mul]
    change (expand S 2 F).coeff (2*b+1) = 0
    rw [coeff_expand (by decide : 0 < 2), if_neg (by omega)]

theorem trace_upto (z : S) (F : Polynomial S) (b : ℕ) :
    upto ((1-X^2)*C (1-z)^2*X^2*change S F) (2*b+2) =
      (1-z)^2 * F.coeff b := by
  rw [show (1-X^2)*C (1-z)^2*X^2*change S F =
    (1-X)*(X^2*(C ((1-z)^2)*((1+X)*change S F))) by rw [map_pow]; ring]
  rw [telescope, coeff_X_pow_mul, coeff_C_mul, closed_coeff]

def volume (ys : List Bool) (k h : ℕ) : ℤ :=
  upto (upto (paths (X : Polynomial ℤ) ys) k) h

def certificate (ys : List Bool) (b : ℕ) : Polynomial ℤ :=
  weighted (extracted ys (X : Polynomial ℤ) b).coeff X b

/-- Every list of center bits, even cutoff at least two and any radius. -/
theorem difference (ys : List Bool) (b h : ℕ) :
    volume (sorted ys) (2*b+2) h - volume ys (2*b+2) h =
      ((1-X) * certificate ys b).coeff h := by
  obtain ⟨F, hf, hc⟩ := path_formula ys (X : Polynomial ℤ)
  unfold volume certificate
  rw [← upto_sub, ← upto_sub, hf, trace_upto, hc, pow_two, mul_assoc, telescope]

#print axioms telescope
#print axioms closed_coeff
#print axioms trace_upto
#print axioms difference
end Wang.PathSums
