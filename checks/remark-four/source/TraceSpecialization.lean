import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Algebra at the two specializations of the trace difference

These identities check the two encoded letters, the trace and determinant
parameters, the elementary two-root division step, and both cancellations
in Part II. They do not construct the trace polynomial for general words
or prove its two diagonal evaluations. The cancellation lemmas explicitly
assume its factorized gap. They do not assert an identity of coefficients,
the reciprocal reconstruction, or a count of paths.
-/

namespace Wang.TraceSpecialization

variable {S : Type*} [CommRing S]

abbrev Mat₂ (S : Type*) := Matrix (Fin 2) (Fin 2) S

def primedA (z t v : S) : Mat₂ S := !![1, 1; t * v, z]
def primedB (z t v : S) : Mat₂ S := !![z, t; v, 1]

def slotOne (z t u : S) : Mat₂ S := !![1, u; z, t]
def slotZero (u : S) : Mat₂ S := !![0, u; 1, 0]

theorem encode_letters (z t u v : S) (huv : u * v = 1) :
    slotOne z t u * slotZero u = u • primedA z t v ∧
    slotZero u * slotOne z t u = u • primedB z t v := by
  have htv : u * (t * v) = t := by
    rw [mul_left_comm, huv, mul_one]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [slotOne, slotZero, primedA, primedB, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, huv, htv]
  all_goals ring

def commonTrace (z : S) := 1 + z
def commonDet (z t v : S) := z - t * v
def mixedTrace (z t v : S) := 2 * commonDet z t v + v * (1 + t)^2

theorem primed_invariants (z t v : S) :
    Matrix.trace (primedA z t v) = commonTrace z ∧
    Matrix.trace (primedB z t v) = commonTrace z ∧
    Matrix.det (primedA z t v) = commonDet z t v ∧
    Matrix.det (primedB z t v) = commonDet z t v ∧
    Matrix.trace (primedA z t v * primedB z t v) = mixedTrace z t v := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [primedA, primedB, commonTrace, commonDet, mixedTrace,
      Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two] <;> ring

def pathA (z x : S) : Mat₂ S := !![1, x * z; x, z]
def pathB (z x : S) : Mat₂ S := !![z, x; x * z, 1]
def changeBasis (x : S) : Mat₂ S := !![x, 0; 0, 1]

/-- The two transposed transfer letters, without inverting the change of basis. -/
theorem path_intertwining (z x : S) :
    changeBasis x * primedA z z (x^2) = (pathA z x).transpose * changeBasis x ∧
    changeBasis x * primedB z z (x^2) = (pathB z x).transpose * changeBasis x := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [changeBasis, primedA, primedB, pathA, pathB, Matrix.transpose_apply,
      Matrix.mul_apply, Fin.sum_univ_two] <;> ring

section Division

open Polynomial

/-- Apply this before specialization, where the two roots are distinct.
The roots and the existence of the word polynomial are separate obligations. -/
theorem trace_gap_division [IsDomain S] (P : Polynomial S) (r p : S)
    (hne : r^2 - 2 * p ≠ 2 * p)
    (hfirst : P.eval (2 * p) = 0)
    (hsecond : P.eval (r^2 - 2 * p) = 0) :
    ∃ Q : Polynomial S, P = (X - C (2 * p)) * (C (r^2 - 2 * p) - X) * Q := by
  have hdiv : X - C (2 * p) ∣ P := Polynomial.dvd_iff_isRoot.mpr hfirst
  obtain ⟨F, hF⟩ := hdiv
  rw [hF, eval_mul, eval_sub, eval_X, eval_C] at hsecond
  have hroot : F.eval (r^2 - 2 * p) = 0 :=
    (mul_eq_zero.mp hsecond).resolve_left (sub_ne_zero.mpr hne)
  have hdiv' : X - C (r^2 - 2 * p) ∣ F := Polynomial.dvd_iff_isRoot.mpr hroot
  obtain ⟨G, hG⟩ := hdiv'
  refine ⟨-G, ?_⟩
  rw [hF, hG]
  ring

end Division

/-- The hypothesis on the grouped trace minus the original trace. -/
def FactoredGap (z t v grouped original c : S) : Prop :=
  grouped - original =
    (mixedTrace z t v - 2 * commonDet z t v) *
      ((commonTrace z)^2 - 2 * commonDet z t v - mixedTrace z t v) * c

theorem primed_gap {z t v grouped original c : S}
    (h : FactoredGap z t v grouped original c) :
    grouped - original =
      v * (1 + t)^2 * ((z - 1)^2 - v * (1 - t)^2) * c := by
  unfold FactoredGap at h
  rw [h]
  unfold mixedTrace commonTrace commonDet
  ring

/-- At infinity, a is (z−1)²/(1−t)² and f is the geometric series
in a/v. The two displayed relations suffice without a domain hypothesis. -/
theorem cancel_at_infinity {z t v grouped original c a f : S}
    (h : FactoredGap z t v grouped original c)
    (ha : a * (1 - t)^2 = (z - 1)^2) (hf : (v - a) * f = v) :
    original * f = grouped * f + v^2 * (1 - t^2)^2 * c := by
  have hden : (v * (1 - t)^2 - (z - 1)^2) * f = v * (1 - t)^2 := by
    rw [← ha]
    calc
      _ = (1 - t)^2 * ((v - a) * f) := by ring
      _ = _ := by rw [hf]; ring
  calc
    original * f = grouped * f - (grouped - original) * f := by ring
    _ = grouped * f + v * (1 + t)^2 * c *
        ((v * (1 - t)^2 - (z - 1)^2) * f) := by
      rw [primed_gap h]
      ring
    _ = _ := by rw [hden]; ring

/-- After the independent polynomial reconstruction, specialize t = z.
The cumulative factors are visible before any division. -/
theorem gap_at_zero {z v grouped original c : S}
    (h : FactoredGap z z v grouped original c) :
    grouped - original = (1 - v) * (1 - z) * (v * (1 - z) * (1 + z)^2 * c) := by
  rw [primed_gap h]
  ring

/-- Here fv and fz are the two cumulative series expanded at zero. -/
theorem cancel_at_zero {z v grouped original c fv fz : S}
    (h : FactoredGap z z v grouped original c)
    (hv : (1 - v) * fv = 1) (hz : (1 - z) * fz = 1) :
    (grouped - original) * fv * fz = v * (1 - z) * (1 + z)^2 * c := by
  rw [gap_at_zero h]
  calc
    _ = ((1 - v) * fv) * ((1 - z) * fz) * (v * (1 - z) * (1 + z)^2 * c) := by ring
    _ = _ := by rw [hv, hz, one_mul, one_mul]

#print axioms encode_letters
#print axioms primed_invariants
#print axioms path_intertwining
#print axioms trace_gap_division
#print axioms primed_gap
#print axioms cancel_at_infinity
#print axioms gap_at_zero
#print axioms cancel_at_zero

end Wang.TraceSpecialization
