import MapTail

/-! The maximal-degree tail of the cyclic product. This argument keeps
track of a formal degree bound even when a slot has zero length and the
actual degree of the product drops. -/
noncomputable section
namespace Wang.TopSlot
open Polynomial Wang.TraceTail Wang.TraceSpecialization Wang.EncodeTail
  Wang.FoldScale Wang.MapTail WangSorting.IntervalCone

variable {S : Type*} [CommRing S]
set_option maxHeartbeats 1200000

private structure Peak (M : Mat₂ (Polynomial S)) (n : ℕ) (u d : S) : Prop where
  above : ∀ i j k, n < k → (M i j).coeff k = 0
  hi : (M 0 0).coeff n = u
  lo : (M 1 1).coeff n = d
  right : (M 0 1).coeff n = 0
  left : (M 1 0).coeff n = 0

private def edge (c r x y : S) : Mat₂ (Polynomial S) :=
  !![X*C x, C c; C r, X*C y]

private theorem peak_one : Peak (1 : Mat₂ (Polynomial S)) 0 1 1 := by
  constructor
  · intro i j k hk
    cases k with
    | zero => omega
    | succ k =>
      by_cases he : i = j
      · subst j
        simp [coeff_one]
      · simp [he]
  · simp
  · simp
  · simp
  · simp

private theorem advance {M : Mat₂ (Polynomial S)} {n : ℕ} {u d : S}
    (c r x y : S) (h : Peak M n u d) :
    Peak (edge c r x y * M) (n+1) (x*u) (y*d) := by
  have h₀ (j : Fin 2) (k : ℕ) :
      ((edge c r x y * M) 0 j).coeff (k+1) =
        x * (M 0 j).coeff k + c * (M 1 j).coeff (k+1) := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    change ((X*C x)*(M 0 j) + C c*(M 1 j)).coeff (k+1) = _
    rw [coeff_add, mul_assoc, coeff_X_mul, coeff_C_mul, coeff_C_mul]
  have h₁ (j : Fin 2) (k : ℕ) :
      ((edge c r x y * M) 1 j).coeff (k+1) =
        r * (M 0 j).coeff (k+1) + y * (M 1 j).coeff k := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    change (C r*(M 0 j) + (X*C y)*(M 1 j)).coeff (k+1) = _
    rw [coeff_add, mul_assoc, coeff_X_mul, coeff_C_mul, coeff_C_mul]
  constructor
  · intro i j k hk
    cases k with
    | zero => omega
    | succ k =>
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · rw [h₀, h.above 0 j k (by omega), h.above 1 j (k+1) (by omega)]
        simp
      · rw [h₁, h.above 0 j (k+1) (by omega), h.above 1 j k (by omega)]
        simp
  · rw [h₀, h.hi, h.above 1 0 (n+1) (by omega), mul_zero, add_zero]
  · rw [h₁, h.lo, h.above 0 1 (n+1) (by omega), mul_zero, zero_add]
  · rw [h₀, h.right, h.above 1 1 (n+1) (by omega)]
    simp
  · rw [h₁, h.left, h.above 0 0 (n+1) (by omega)]
    simp

private theorem map_geom (z : S) (a : ℕ) : geom (C z) a = C (geom z a) := by
  induction a with
  | zero => simp [geom]
  | succ a ih => rw [geom_succ, geom_succ, ih, map_add, map_pow]

private theorem slot_form (z t : S) (a : ℕ) :
    slot (C z) (C t) X a = edge 1 (z^a) (geom z a) (t * geom z a) := by
  simp [slot, edge, map_geom, mul_assoc]
  ring

private theorem flag_form (z t : S) (a : ℕ) :
    flag (C z) (C t) X a =
      edge (1+t) ((1+t)*z^a) (geom z a) (t^2 * geom z a) := by
  simp [flag, edge, map_geom, mul_assoc]

private def full (z t : S) (f l : List ℕ) : Mat₂ (Polynomial S) :=
  (f.map (flag (C z) (C t) X)).prod * (l.map (slot (C z) (C t) X)).prod

private theorem ordinary_peak (z t : S) (l : List ℕ) :
    Peak (l.map (slot (C z) (C t) X)).prod l.length
      (l.map (geom z)).prod (t^l.length * (l.map (geom z)).prod) := by
  induction l with
  | nil => simpa using (peak_one (S:=S))
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, slot_form]
    rw [show t^(l.length+1) * (geom z a * (l.map (geom z)).prod) =
      (t*geom z a) * (t^l.length * (l.map (geom z)).prod) by rw [pow_succ]; ring]
    exact advance _ _ _ _ ih

private theorem full_peak (z t : S) (f l : List ℕ) :
    Peak (full z t f l) (f.length+l.length)
      ((f++l).map (geom z)).prod
      (t^(2*f.length+l.length) * ((f++l).map (geom z)).prod) := by
  induction f with
  | nil => simpa [full] using ordinary_peak z t l
  | cons a f ih =>
    have hm : full z t (a::f) l = flag (C z) (C t) X a * full z t f l := by
      simp only [full, List.map_cons, List.prod_cons, mul_assoc]
    simp only [hm, flag_form, List.length_cons, List.cons_append, List.map_cons, List.prod_cons]
    rw [show f.length+1+l.length = f.length+l.length+1 by omega,
      show 2*(f.length+1)+l.length = 2*f.length+l.length+2 by omega,
      show t^(2*f.length+l.length+2) * (geom z a * ((f++l).map (geom z)).prod) =
        (t^2*geom z a) * (t^(2*f.length+l.length) * ((f++l).map (geom z)).prod)
        by rw [pow_add t (2*f.length+l.length) 2]; ring]
    exact advance _ _ _ _ ih

theorem top (z t a : S) (f l : List ℕ) :
    F z t a (f.length+l.length) f l =
      (1+t^(2*f.length+l.length)) * ((f++l).map (geom z)).prod := by
  have hp := full_peak z t f l
  have ht : (full z t f l).trace = full z t f l 0 0 + full z t f l 1 1 := by
    simp [Matrix.trace, Fin.sum_univ_two]
  have he : strip (f.length+l.length) (full z t f l).trace =
      C ((1+t^(2*f.length+l.length)) * ((f++l).map (geom z)).prod) := by
    ext i
    rw [strip_coeff, ht, coeff_add]
    cases i with
    | zero =>
      rw [zero_add, hp.hi, hp.lo, coeff_C_zero]
      ring
    | succ i =>
      rw [hp.above 0 0 _ (by omega), hp.above 1 1 _ (by omega)]
      rw [coeff_C, if_neg (by omega), add_zero]
  change (strip (f.length+l.length) (full z t f l).trace).eval a = _
  rw [he,eval_C]

#print axioms top
end Wang.TopSlot
