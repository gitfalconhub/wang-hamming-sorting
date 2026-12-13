import TraceRebuild
import JointWeights

/-! Identification of the evaluated trace quotient with the weighted
sum of the extracted coefficients, without sign hypotheses. -/
noncomputable section
namespace Wang.JointTrace
open Polynomial Finset Wang.TraceRebuild Wang.UniversalGap Wang.ShiftBasis
  Wang.QuotientMirror Wang.ReciprocalRebuild WangSorting.JointWeights
  WangSorting.IntervalCone
variable {S : Type*} [CommRing S]
set_option maxHeartbeats 1250000

theorem ext_single (j : ℕ) :
    extended (X^j : Polynomial S) = pulse (j : ℤ) := by
  funext i
  unfold extended pulse
  by_cases hi : i < 0
  · rw [if_pos hi, if_neg (by omega)]
  rw [if_neg hi, coeff_X_pow]
  split_ifs <;> first | rfl | omega

theorem ext_shift (P : Polynomial S) (j : ℕ) (i : ℤ) :
    extended (X^j * P) i = extended P (i-j) := by
  unfold extended
  by_cases hi : i < 0
  · simp [hi,show i-j < 0 by omega]
  rw [if_neg hi, coeff_X_pow_mul']
  by_cases h : (j : ℤ) ≤ i
  · simp [show j ≤ i.toNat by omega, show ¬i-j < 0 by omega,
      show (i-j).toNat = i.toNat-j by omega]
  · simp [show ¬j ≤ i.toNat by omega, show i-j < 0 by omega]

theorem ext_box (m : ℕ) (P : Polynomial S) :
    extended (geom (X^2) m * P) = evenBox m (extended P) := by
  funext i
  induction m with
  | zero => simp [geom, extended, evenBox]
  | succ m ih =>
    rw [geom_succ, add_mul, extended_add, ih, ← pow_mul, ext_shift, boxLast]
    simp

def boxes (b j : ℕ) : Polynomial S :=
  geom (X^2) (shortSide b j) * (geom (X^2) (longSide b j) * X^j)

theorem ext_boxes (b j : ℕ) :
    extended (boxes b j : Polynomial S) = kernel b j := by
  rw [boxes, ext_box, ext_box, ext_single, kernel]

theorem polynomial_rebuild (ys : List Bool) {Q : Triple} (h : Represents (sorted ys) ys Q)
    (z : S) (b : ℕ) :
    L z Q b = ∑ j ∈ range (b+1), C ((extracted ys z b).coeff j) * boxes b j := by
  ext i
  have hh := congrFun (from_trace ys h z b) (i : ℤ)
  rw [finsetSum_coeff]
  simp only [coeff_C_mul]
  simpa only [rebuild, ← ext_boxes, extended, if_neg (show ¬(i:ℤ) < 0 by omega),
    Int.toNat_natCast] using hh

theorem twice (z : S) (m : ℕ) :
    (1+z)*geom (z^2) m = geom z (2*m) := by
  induction m with
  | zero => simp [geom]
  | succ m ih =>
    rw [geom_succ, mul_add, ih, ← pow_mul, Nat.mul_succ, geom_join z (2*m),
        show geom z 2 = 1+z by simp [geom, sum_range_succ]]
    ring

theorem eval_box (z : S) (m : ℕ) :
    (geom (X^2 : Polynomial S) m).eval z = geom (z^2) m := by
  induction m with
  | zero => simp [geom]
  | succ m ih =>
    rw [geom_succ, eval_add, ih, eval_pow, eval_pow, eval_X, geom_succ]

def weighted (P : ℕ → S) (z : S) (b : ℕ) : S :=
  ∑ j ∈ range (b+1), P j * (z^j * geom z (lower (b-j)) * geom z (upper (b-j)))

theorem evaluated (ys : List Bool) {Q : Triple} (h : Represents (sorted ys) ys Q)
    (z : S) (b : ℕ) :
    (1+z)^2 * (L z Q b).eval z = weighted (extracted ys z b).coeff z b := by
  rw [polynomial_rebuild ys h, eval_finsetSum, mul_sum, weighted]
  refine sum_congr rfl fun j _ => ?_
  rw [eval_mul, eval_C, boxes, eval_mul, eval_box, eval_mul, eval_box, eval_pow, eval_X,
      show lower (b-j) = 2 * shortSide b j by unfold lower shortSide; omega,
      show upper (b-j) = 2 * longSide b j by unfold upper longSide; omega,
      ← twice, ← twice]
  ring

theorem weighted_conv (P : ℕ → S) (z v : S) (hv : v*z = 1) (b : ℕ) :
    weighted P z b = z^(b+1) * conv (initial z v) P b := by
  rw [weighted, conv, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have h : z^(b+1) * v^(b-j+1) = z^j := by
    have hj' := mem_range.mp hj
    rw [show b+1=j+(b-j+1) by omega, pow_add, mul_assoc, ← mul_pow, mul_comm z v,
      hv, one_pow, mul_one]
  rw [initial, ← h]
  ring

theorem joint_word (ys : List Bool) :
    ∃ Q : Triple, Represents (sorted ys) ys Q ∧ ∀ (z v : S), v*z=1 → ∀ b : ℕ,
      (1+z)^2 * (L z Q b).eval z =
        z^(b+1) * conv (initial z v) (extracted ys z b).coeff b := by
  obtain ⟨Q,h⟩ := exists_quotient (sorted_perm ys)
  refine ⟨Q,h,fun z v hv b => ?_⟩
  rw [evaluated ys h, weighted_conv _ z v hv]

#print axioms ext_boxes
#print axioms polynomial_rebuild
#print axioms evaluated
#print axioms weighted_conv
#print axioms joint_word
end Wang.JointTrace
