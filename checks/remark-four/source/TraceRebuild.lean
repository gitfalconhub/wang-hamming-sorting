import TraceTail
import IntervalCone

/-! Reconstruct the coefficients of L from a finite polynomial tail
of the primed trace of any binary word. No symmetry, vanishing or
factorization hypotheses are needed in the final theorem. -/
noncomputable section
namespace Wang.TraceRebuild
open Polynomial Wang.TraceTail Wang.GroupedVanish Wang.UniversalGap Wang.ShiftBasis
  Wang.QuotientMirror Wang.ReciprocalRebuild Wang.TraceSpecialization
  WangSorting.IntervalCone
variable {S : Type*} [CommRing S]
set_option maxHeartbeats 1500000

theorem vanishing (a z t : S) (b l m : ℕ) :
    t^(b+1) ∣ tail a (b+2) (grouped z t l m) := by
  rw [tail, eval_eq_sum_range]
  apply Finset.dvd_sum
  intro i _
  apply dvd_mul_of_dvd_left
  rw [strip_coeff, show i+(b+2)=b+1+i+1 by omega]
  exact dvd_trans (pow_dvd_pow t (Nat.le_add_right _ _)) (grouped_padding z t l m (b+1+i))

def factor (z t : S) (b : ℕ) := (z-1)^2 * (geom t (b+1))^2

theorem factor_dvd (z t : S) (b : ℕ) :
    t^(b+1) ∣ (1-t^2)^2 * factor z t b - (1+t)^2 * (z-1)^2 := by
  refine ⟨(1+t)^2 * (z-1)^2 * (t^(b+1)-2), ?_⟩
  unfold factor
  rw [show 1-t^2 = (1+t)*(1-t) by ring, mul_pow]
  have h := geom_delta t (b+1)
  calc
    _ = (1+t)^2*(z-1)^2 * (((1-t)*geom t (b+1))^2-1) := by ring
    _ = _ := by rw [h]; ring

theorem discrepancy (ys : List Bool) {Q : Triple} (h : Represents (sorted ys) ys Q)
    (z t a : S) (b : ℕ) :
    tail a (b+2) (primed z t ys) - (1-t^2)^2 * (quotient z t Q).coeff b =
      tail a (b+2) (grouped z t (ys.count true) (ys.count false)) +
      ((1-t^2)^2 * a - (1+t)^2 * (z-1)^2) * tail a (b+1) (quotient z t Q) := by
  let G := grouped z t (ys.count true) (ys.count false)
  have hg : G - primed z t ys = X * (1 + C t)^2 *
      ((C z-1)^2 - X*(1-C t)^2) * quotient z t Q :=
    primed_gap (encoded_gap h (C z) (C t) X)
  have he : primed z t ys + C ((1+t)^2 * (z-1)^2) * (X*quotient z t Q) =
      G + C ((1-t^2)^2) * (X*(X*quotient z t Q)) := by
    simp only [map_mul,map_pow,map_sub,map_add,map_one]
    linear_combination -hg
  have ht := congrArg (tail a (b+2)) he
  rw [tail_add,tail_add,tail_mul,tail_mul,tail_shift,tail_shift,tail_shift,
      tail_step a b (quotient z t Q)] at ht
  unfold G at ht
  linear_combination ht

def extracted (ys : List Bool) (z : S) (b : ℕ) : Polynomial S :=
  tail (factor (C z) X b) (b+2) (primed (C z) X ys)

theorem low_coefficients (ys : List Bool) {Q : Triple}
    (h : Represents (sorted ys) ys Q) (z : S) (b : ℕ) :
    (X : Polynomial S)^(b+1) ∣ extracted ys z b - (1-X^2)^2 * L z Q b := by
  change X^(b+1) ∣ tail (factor (C z) X b) (b+2) (primed (C z) X ys) -
    (1-X^2)^2 * (quotient (C z) X Q).coeff b
  rw [discrepancy ys h]
  exact dvd_add (vanishing _ _ _ _ _ _) (dvd_mul_of_dvd_left (factor_dvd _ _ _) _)

theorem ext_step (P : Polynomial S) (i : ℤ) :
    extended ((1-X^2)*P) i = stepSub (extended P) i := by
  unfold extended stepSub
  by_cases hi : i < 0
  · simp [hi,show i-2 < 0 by omega]
  rw [if_neg hi, sub_mul, one_mul, coeff_sub, coeff_X_pow_mul']
  by_cases h : (2 : ℤ) ≤ i
  · simp [hi, show 2 ≤ i.toNat by omega, show ¬i-2 < 0 by omega,
      show (i-2).toNat = i.toNat-2 by omega]
  · simp [hi, show ¬2 ≤ i.toNat by omega, show i-2 < 0 by omega]

theorem from_trace (ys : List Bool) {Q : Triple} (h : Represents (sorted ys) ys Q)
    (z : S) (b : ℕ) :
    extended (L z Q b) = rebuild b (extracted ys z b).coeff := by
  apply reconstruct_L
  intro i hi
  have hc := X_pow_dvd_iff.mp (low_coefficients ys h z b) i (by omega)
  rw [coeff_sub,sub_eq_zero,pow_two (1-X^2),mul_assoc] at hc
  rw [hc]
  have he := ext_step ((1-X^2)*L z Q b) (i : ℤ)
  rw [show extended ((1-X^2)*L z Q b) = stepSub (extended (L z Q b)) from
    funext (ext_step (L z Q b))] at he
  simpa [extended, show ¬(i : ℤ) < 0 by omega] using he.symm

theorem for_every_word (ys : List Bool) :
    ∃ Q : Triple, Represents (sorted ys) ys Q ∧ ∀ (z : S) (b : ℕ),
      extended (L z Q b) = rebuild b (extracted ys z b).coeff := by
  obtain ⟨Q,h⟩ := exists_quotient (sorted_perm ys)
  exact ⟨Q, h, fun z b => from_trace ys h z b⟩

#print axioms vanishing
#print axioms factor_dvd
#print axioms discrepancy
#print axioms low_coefficients
#print axioms ext_step
#print axioms from_trace
#print axioms for_every_word

end Wang.TraceRebuild
