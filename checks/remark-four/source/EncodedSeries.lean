import MapTail
import SeriesWeights

/-! Finite extraction and formal power series agree at the encoded slots.
The agreement is required only through the requested order b. -/
noncomputable section
namespace Wang.EncodedSeries
open Wang.LaurentSign Wang.TraceRebuild Wang.TraceTail Wang.SeriesWeights
  Wang.MapTail Wang.EncodeTail WangSorting.IntervalCone
set_option maxHeartbeats 1200000

/-- Equality through a specified finite degree, inclusive. -/
def Through (b : ℕ) (p q : PowerSeries L) : Prop :=
  ∀ i : ℕ, i ≤ b → PowerSeries.coeff i p = PowerSeries.coeff i q

namespace Through
variable {b : ℕ} {p q r s : PowerSeries L}

theorem add (hp : Through b p q) (hr : Through b r s) : Through b (p+r) (q+s) := by
  intro i hi
  rw [map_add, map_add, hp i hi, hr i hi]

theorem mul (hp : Through b p q) (hr : Through b r s) : Through b (p*r) (q*s) := by
  intro i hi
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ij hij => ?_
  have hs := Finset.mem_antidiagonal.mp hij
  rw [hp ij.1 (by omega), hr ij.2 (by omega)]

theorem pow (hp : Through b p q) (k : ℕ) : Through b (p^k) (q^k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact fun _ _ => rfl
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul hp

theorem eval (hp : Through b p q) (P : Polynomial (PowerSeries L)) :
    Through b (P.eval p) (P.eval q) := by
  induction P using Polynomial.induction_on' with
  | add a c ha hc =>
    rw [Polynomial.eval_add, Polynomial.eval_add]
    exact ha.add hc
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval_mul, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_X]
    exact Through.mul (fun _ _ => rfl) (hp.pow n)

end Through

/-- Send polynomial coefficients in the mismatch variable to Laurent
polynomials, then include the finite t polynomial in the series ring. -/
def promote : Polynomial (Polynomial ℤ) →+* PowerSeries L :=
  Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.mapRingHom Polynomial.toLaurent)

theorem promote_coeff (P : Polynomial (Polynomial ℤ)) (i : ℕ) :
    PowerSeries.coeff i (promote P) = Polynomial.toLaurent (P.coeff i) := by
  change PowerSeries.coeff i ((P.map Polynomial.toLaurent : Polynomial L) : PowerSeries L) = _
  rw [Polynomial.coeff_coe, Polynomial.coeff_map]

theorem promote_C (u : Polynomial ℤ) :
    promote (Polynomial.C u) = PowerSeries.C (Polynomial.toLaurent u) := by
  change (((Polynomial.C u).map Polynomial.toLaurent : Polynomial L) : PowerSeries L) = _
  rw [Polynomial.map_C, Polynomial.coe_C]

theorem promote_X : promote Polynomial.X = PowerSeries.X := by
  change ((Polynomial.map Polynomial.toLaurent (Polynomial.X : Polynomial (Polynomial ℤ)) :
    Polynomial L) : PowerSeries L) = _
  rw [Polynomial.map_X, Polynomial.coe_X]

theorem arg_through (b : ℕ) :
    Through b (arg z)
      (promote ((Polynomial.C (Polynomial.X : Polynomial ℤ) - 1) *
        geom Polynomial.X (b+1))) := by
  intro i hi
  have hg : (geom (Polynomial.X : Polynomial (Polynomial ℤ)) (b+1)).coeff i = 1 := by
    rw [geom, Polynomial.finsetSum_coeff]
    simp [Polynomial.coeff_X_pow, hi]
  have hc : Polynomial.C (Polynomial.X : Polynomial ℤ) - 1 =
      Polynomial.C ((Polynomial.X : Polynomial ℤ) - 1) := by rw [map_sub, map_one]
  rw [arg, PowerSeries.coeff_mk, promote_coeff, hc, Polynomial.coeff_C_mul, hg,
    mul_one, map_sub, map_one]
  rfl

theorem square_through (b : ℕ) :
    Through b ((arg z)^2)
      (promote (factor (Polynomial.C (Polynomial.X : Polynomial ℤ)) Polynomial.X b)) := by
  have h := (arg_through b).pow 2
  rw [← map_pow, mul_pow] at h
  exact h

theorem finite_tail (ys : List Bool) (b : ℕ) :
    promote (extracted ys (Polynomial.X : Polynomial ℤ) b) =
      tail (promote (factor (Polynomial.C (Polynomial.X : Polynomial ℤ)) Polynomial.X b))
        (b+2) (primed (PowerSeries.C z) PowerSeries.X ys) := by
  rw [extracted, map_tail, map_primed, promote_C, promote_X]
  rfl

theorem agree (ys : List Bool) (b i : ℕ) (hi : i ≤ b) :
    PowerSeries.coeff i (F (PowerSeries.C z) PowerSeries.X (arg z) (2*b+4) [] (encode ys)) =
      Polynomial.toLaurent ((extracted ys (Polynomial.X : Polynomial ℤ) b).coeff i) := by
  rw [F, List.map_nil, List.prod_nil, one_mul, encode_tail, ← promote_coeff, finite_tail]
  exact (square_through b).eval
    (strip (b+2) (primed (PowerSeries.C z) PowerSeries.X ys)) i hi

#print axioms Through.eval
#print axioms promote_coeff
#print axioms arg_through
#print axioms square_through
#print axioms finite_tail
#print axioms agree
end Wang.EncodedSeries
