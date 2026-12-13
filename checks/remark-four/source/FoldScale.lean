import EncodeTail

/-! Scaling in the inverse change variable at the terminal flag count.
The letter identity also holds when the length of the slot is zero.
Only the final cancellation uses the domain hypothesis. -/
noncomputable section
namespace Wang.FoldScale

open Polynomial Wang.TraceTail Wang.TraceSpecialization Wang.EncodeTail
  WangSorting.IntervalCone

variable {S : Type*} [CommRing S]
set_option maxHeartbeats 1200000

def flag (z t x : S) (a : ℕ) : Mat₂ S :=
  !![x * geom z a, 1+t; (1+t)*z^a, x*t^2*geom z a]

def scale (c : S) : Polynomial S →+* Polynomial S :=
  compRingHom (C c * X)

theorem scale_C (c z : S) : scale c (C z) = C z := by
  simp [scale]

theorem scale_X (c : S) : scale c X = C c * X := by
  simp [scale]

theorem scale_geom (c z : S) (j : ℕ) :
    scale c (geom (C z) j) = geom (C z) j := by
  simp only [geom, map_sum, map_pow, scale_C]

theorem coeff_scale (c : S) (P : Polynomial S) (i : ℕ) :
    (scale c P).coeff i = c^i * P.coeff i := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, coeff_add, coeff_add, hf, hg, mul_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul (scale c), map_pow (scale c),
      scale_C, scale_X, mul_pow, ← map_pow C]
    simp only [coeff_C_mul, coeff_X_pow]
    split_ifs with h
    · subst i
      ring
    · ring

theorem strip_scale (c : S) (m : ℕ) (P : Polynomial S) :
    strip m (scale c P) = C (c^m) * scale c (strip m P) := by
  ext i
  rw [strip_coeff, coeff_scale, coeff_C_mul, coeff_scale, strip_coeff, pow_add]
  ring

theorem eval_scale (a c : S) (P : Polynomial S) :
    (scale c P).eval a = P.eval (c*a) := by
  change (P.comp (C c * X)).eval a = _
  rw [eval_comp, eval_mul, eval_C, eval_X]

theorem tail_scale (a c : S) (m : ℕ) (P : Polynomial S) :
    tail a m (scale c P) = c^m * tail (c*a) m P := by
  rw [tail, strip_scale, eval_mul, eval_C, eval_scale, tail]

def lift (c : S) (A : Mat₂ (Polynomial S)) : Mat₂ (Polynomial S) :=
  A.map (scale c)

theorem lift_one (c : S) : lift c 1 = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [lift]
  · simp [lift, Matrix.one_apply_ne h]

theorem lift_mul (c : S) (A B : Mat₂ (Polynomial S)) :
    lift c (A * B) = lift c A * lift c B := by
  ext i j
  simp [lift, Matrix.mul_apply, Fin.sum_univ_two]

theorem lift_trace (c : S) (A : Mat₂ (Polynomial S)) :
    scale c (Matrix.trace A) = Matrix.trace (lift c A) := by
  simp [lift, Matrix.trace, Fin.sum_univ_two]

theorem lift_flag (z t : S) (a : ℕ) :
    lift (1+t) (flag (C z) (C t) X a) =
      C (1+t) • slot (C z) (C (t^2)) X a := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lift, flag, slot, scale_C, scale_X, scale_geom, smul_eq_mul]
  all_goals ring

theorem lift_prod (z t : S) (l : List ℕ) :
    lift (1+t) ((l.map (flag (C z) (C t) X)).prod) =
      C (1+t)^l.length • (l.map (slot (C z) (C (t^2)) X)).prod := by
  induction l with
  | nil => simp [lift_one]
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
      lift_mul, lift_flag, ih, List.length_cons, pow_succ' (C (1+t)) l.length,
      smul_mul_assoc, mul_smul_comm, smul_smul]

theorem scale_all (z t : S) (l : List ℕ) :
    scale (1+t) (Matrix.trace ((l.map (flag (C z) (C t) X)).prod)) =
      C ((1+t)^l.length) * Matrix.trace ((l.map (slot (C z) (C (t^2)) X)).prod) := by
  rw [lift_trace, lift_prod, Matrix.trace_smul, smul_eq_mul, map_pow C (1+t) l.length]

theorem all_flag (z t a : S) (l : List ℕ) (m : ℕ) (hm : m ≤ l.length)
    (hn : 1+t ≠ 0) [IsDomain S] :
    tail ((1+t)*a) m (Matrix.trace ((l.map (flag (C z) (C t) X)).prod)) =
      (1+t)^(l.length-m) *
        tail a m (Matrix.trace ((l.map (slot (C z) (C (t^2)) X)).prod)) := by
  have he := congrArg (tail a m) (scale_all z t l)
  rw [tail_scale, tail_mul] at he
  apply mul_left_cancel₀ (pow_ne_zero m hn)
  rw [he, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hm]

#print axioms coeff_scale
#print axioms tail_scale
#print axioms lift_flag
#print axioms scale_all
#print axioms all_flag
end Wang.FoldScale
