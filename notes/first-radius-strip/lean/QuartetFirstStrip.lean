import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.LinearAlgebra.Matrix.Trace

namespace WangSorting.QuartetFirstStrip

open Finset Polynomial

private theorem subset_weight_floor {ι : Type*} (s : Finset ι) (len : ι → ℕ)
    (positive : ∀ i ∈ s, 0 < len i) {a : ι} (ha : a ∈ s)
    {extra : ℕ} (long : extra + 1 ≤ len a) :
    s.card + extra ≤ ∑ i ∈ s, len i := by
  classical
  have base : ∑ i ∈ s.erase a, (1 : ℕ) ≤ ∑ i ∈ s.erase a, len i := by
    exact sum_le_sum fun i hi => positive i (mem_of_mem_erase hi)
  have weights := sum_erase_add s len ha
  simp only [sum_const, smul_eq_mul, mul_one, card_erase_of_mem ha] at base
  have nonempty := card_pos.mpr ⟨a, ha⟩
  omega

/-- The nonempty supported first-strip terms never use a peer of length five
or more. This is an equality of the complete truncated subset sums for any
coefficient family with the established lower support. Terms beyond the
radius use index zero, where the quartet coefficients vanish. -/
theorem clip_first_strip {ι : Type*} (terms : Finset (Finset ι)) (len : ι → ℕ)
    (p : ℕ) (coeff : Finset ι → ℕ → ℤ) (positive : ∀ i, 0 < len i)
    (short_support : ∀ s ∈ terms, s.Nonempty → s.card + 3 < p → ∀ j, coeff s j = 0) :
    (∑ s ∈ terms, coeff s (p + 1 - ∑ i ∈ s, len i)) =
      ∑ s ∈ terms, coeff s (p + 1 - ∑ i ∈ s, min 5 (len i)) := by
  apply sum_congr rfl
  intro s hs
  by_cases unclipped : ∀ i ∈ s, len i ≤ 5
  · have equal : ∑ i ∈ s, len i = ∑ i ∈ s, min 5 (len i) :=
      sum_congr rfl fun i hi => (min_eq_right (unclipped i hi)).symm
    rw [equal]
  · push Not at unclipped
    obtain ⟨a, ha, long⟩ := unclipped
    by_cases short : s.card + 3 < p
    · rw [short_support s hs ⟨a, ha⟩ short, short_support s hs ⟨a, ha⟩ short]
    · have before := subset_weight_floor s len (fun i _ => positive i) ha (extra := 4) (by omega)
      have after := subset_weight_floor s (fun i => min 5 (len i)) (extra := 4)
        (fun i _ => lt_min (by decide) (positive i)) ha (le_min le_rfl (by omega))
      rw [show p + 1 - (∑ i ∈ s, len i) = 0 by omega,
        show p + 1 - (∑ i ∈ s, min 5 (len i)) = 0 by omega]

/-- A proper first-strip radius remains proper after shortening long runs. -/
theorem proper_after_clip {ι : Type*} (runs : Finset ι) (len : ι → ℕ)
    (positive : ∀ i, 0 < len i) (proper : runs.card + 2 < ∑ i ∈ runs, len i) :
    runs.card + 2 < ∑ i ∈ runs, min 5 (len i) := by
  by_cases unclipped : ∀ i ∈ runs, len i ≤ 5
  · convert proper using 1
    exact sum_congr rfl fun i hi => min_eq_right (unclipped i hi)
  · push Not at unclipped
    obtain ⟨a, ha, long⟩ := unclipped
    have after := subset_weight_floor runs (fun i => min 5 (len i)) (extra := 4)
      (fun i _ => lt_min (by decide) (positive i)) ha (le_min le_rfl (by omega))
    omega

/-- A length-four peer only occurs in the lowest nonempty layer, where its
first mismatch coefficient is nonnegative. Rounding four up to five can
therefore only lower the first-strip subset sum. -/
theorem round_four_to_five_lower_bound {ι : Type*} (terms : Finset (Finset ι))
    (len : ι → ℕ) (p : ℕ) (coeff : Finset ι → ℕ → ℤ) (positive : ∀ i, 0 < len i)
    (short_support : ∀ s ∈ terms, s.Nonempty → s.card + 3 < p → ∀ j, coeff s j = 0)
    (at_zero : ∀ s ∈ terms, coeff s 0 = 0)
    (lowest_nonnegative : ∀ s ∈ terms, s.card + 3 = p → 0 ≤ coeff s 1) :
    (∑ s ∈ terms, coeff s (p + 1 - ∑ i ∈ s, if len i = 4 then 5 else len i)) ≤
      ∑ s ∈ terms, coeff s (p + 1 - ∑ i ∈ s, len i) := by
  apply sum_le_sum
  intro s hs
  by_cases unchanged : ∀ i ∈ s, len i ≠ 4
  · have equal : (∑ i ∈ s, if len i = 4 then 5 else len i) = ∑ i ∈ s, len i :=
      sum_congr rfl fun i hi => if_neg (unchanged i hi)
    rw [equal]
  · push Not at unchanged
    obtain ⟨a, ha, four⟩ := unchanged
    by_cases short : s.card + 3 < p
    · rw [short_support s hs ⟨a, ha⟩ short, short_support s hs ⟨a, ha⟩ short]
    · have before := subset_weight_floor s len (fun i _ => positive i) ha (extra := 3) (by omega)
      have after := subset_weight_floor s (fun i => if len i = 4 then 5 else len i)
        (fun i _ => by split <;> first | decide | exact positive i) ha (extra := 4) (by simp [four])
      rw [show p + 1 - (∑ i ∈ s, if len i = 4 then 5 else len i) = 0 by omega, at_zero s hs]
      by_cases overweight : p + 1 ≤ ∑ i ∈ s, len i
      · rw [show p + 1 - (∑ i ∈ s, len i) = 0 by omega, at_zero s hs]
      · rw [show p + 1 - (∑ i ∈ s, len i) = 1 by omega]
        exact lowest_nonnegative s hs (by omega)

/-- Three unaffected boundaries in a collision-free four-gap recipient each
offer a constant choice and at least one choice of distance one. Their
linear coefficient and respective quadratic and cubic lower bounds give
the charge estimates for relocating a mark-adjacent change. -/
theorem mark_gap_deficit_bounds (x y z a₂ a₃ : ℤ) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (h₂ : x * y + x * z + y * z ≤ a₂) (h₃ : x * y * z ≤ a₃) :
    1 - a₂ ≤ 0 ∧ 1 + (x + y + z) - a₃ ≤ 3 ∧
      1 + (x + y + z) - a₃ - a₂ ≤ 0 := by
  have xy := mul_nonneg (show 0 ≤ x - 1 by omega) (show 0 ≤ y - 1 by omega)
  have xz := mul_nonneg (show 0 ≤ x - 1 by omega) (show 0 ≤ z - 1 by omega)
  have yz := mul_nonneg (show 0 ≤ y - 1 by omega) (show 0 ≤ z - 1 by omega)
  have product := mul_nonneg xy (show 0 ≤ z - 1 by omega)
  have quad : 3 ≤ a₂ := by nlinarith
  have cubic : x + y + z - 2 ≤ a₃ := by nlinarith
  omega

private def unitCoeff (length degree : ℕ) : ℤ :=
  if degree < length then 1 else 0

private def shiftedUnitCoeff (length degree : ℕ) : ℤ :=
  if degree = 0 then 0 else unitCoeff length (degree - 1)

private def tailCoeff (start degree : ℕ) : ℤ :=
  if start ≤ degree then 1 else 0

/-- The coefficient after using the two compatible shell endpoints closest
to the marked run. The degree is measured after the common mark mismatch
and the weight of the receiving support have been removed. -/
def bothMarkGapDeficit (a b c e degree : ℕ) : ℤ :=
  ∑ j ∈ range (degree + 1),
    (tailCoeff a j * (unitCoeff c (degree - j) + shiftedUnitCoeff e (degree - j)) +
    tailCoeff (c + 1) j * (shiftedUnitCoeff a (degree - j) + unitCoeff b (degree - j)) -
    shiftedUnitCoeff a j * unitCoeff c (degree - j))

private theorem bothMarkGapDeficit_clip (a b c e degree : ℕ) (hd : degree ≤ 3) :
    bothMarkGapDeficit a b c e degree =
      bothMarkGapDeficit (min 4 a) (min 4 b) (min 4 c) (min 4 e) degree := by
  have hu (n i : ℕ) (hi : i ≤ 3) : unitCoeff n i = unitCoeff (min 4 n) i := by
    simp only [unitCoeff, lt_min_iff, show i < 4 by omega, true_and]
  have hs (n i : ℕ) (hi : i ≤ 3) :
      shiftedUnitCoeff n i = shiftedUnitCoeff (min 4 n) i := by
    simp only [shiftedUnitCoeff, hu n (i - 1) (by omega)]
  have ht (n i k : ℕ) (hi : i ≤ 3) :
      tailCoeff (n + k) i = tailCoeff (min 4 n + k) i := by
    have heq : (n + k ≤ i) ↔ (min 4 n + k ≤ i) := by omega
    rw [tailCoeff, tailCoeff]
    split <;> split <;> simp_all
  unfold bothMarkGapDeficit
  apply sum_congr rfl
  intro j hj
  have bound := mem_range.mp hj
  have atA : tailCoeff a j = tailCoeff (min 4 a) j := by
    simpa only [Nat.add_zero] using ht a j 0 (by omega)
  rw [atA, ht c j 1 (by omega), hu c (degree - j) (by omega), hs e (degree - j) (by omega),
    hs a (degree - j) (by omega), hu b (degree - j) (by omega), hs a j (by omega)]

private def bothMarkGapLimit (i : ℕ) : ℤ :=
  if i = 3 then 6 else if i = 2 then 3 else 0

set_option maxRecDepth 4096 in
private theorem bothMarkGapFinite :
    ∀ a b c e i : Fin 4,
      bothMarkGapDeficit (a.val + 1) (b.val + 1) (c.val + 1) (e.val + 1) i.val ≤
        bothMarkGapLimit i.val := by decide

theorem both_mark_gap_deficit_bounds (a b c e : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (he : 0 < e) :
    bothMarkGapDeficit a b c e 0 ≤ 0 ∧ bothMarkGapDeficit a b c e 1 ≤ 0 ∧
      bothMarkGapDeficit a b c e 2 ≤ 3 ∧ bothMarkGapDeficit a b c e 3 ≤ 6 := by
  let ai : Fin 4 := ⟨min 4 a - 1, by omega⟩
  let bi : Fin 4 := ⟨min 4 b - 1, by omega⟩
  let ci : Fin 4 := ⟨min 4 c - 1, by omega⟩
  let ei : Fin 4 := ⟨min 4 e - 1, by omega⟩
  have bounded (i : Fin 4) :
      bothMarkGapDeficit a b c e i.val ≤ bothMarkGapLimit i.val := by
    rw [bothMarkGapDeficit_clip a b c e i.val (by omega)]
    convert bothMarkGapFinite ai bi ci ei i using 2 <;> dsimp [ai, bi, ci, ei] <;> omega
  exact ⟨bounded 0, bounded 1, bounded 2, bounded 3⟩

/-- Convolving the joint marked-gap deficit with the other two boundaries
costs at most eighteen at any first-strip residual degree. -/
theorem both_mark_gap_total_bound (a b c e degree : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (he : 0 < e) (hd : degree ≤ 3) (other : ℕ → ℤ)
    (nonnegative : ∀ i, 0 ≤ other i) (hc₀ : other 0 ≤ 1) (hc₁ : other 1 ≤ 4) :
    (∑ i ∈ range (degree + 1), other (degree - i) * bothMarkGapDeficit a b c e i) ≤ 18 := by
  have ⟨bound₀, bound₁, bound₂, bound₃⟩ := both_mark_gap_deficit_bounds a b c e ha hb hc he
  calc
    _ ≤ ∑ i ∈ range (degree + 1), other (degree - i) * bothMarkGapLimit i := by
      apply sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (nonnegative _)
      have within : i ≤ 3 := by have := mem_range.mp hi; omega
      interval_cases i <;> simpa [bothMarkGapLimit]
    _ ≤ 18 := by
      interval_cases degree <;> simp [sum_range_succ, bothMarkGapLimit] <;> omega

/-- At mismatch variable minus one, the normalized transfer depends only
on the effective bit. The two possible matrices sum to the identity. -/
def negativeMismatchFactor {R : Type*} [Ring R] (t : R) (effective : Bool) :
    Matrix (Fin 2) (Fin 2) R :=
  if effective then !![0, t; -t, 1] else !![1, -t; t, 0]

theorem negative_mismatch_perm {R : Type*} [Ring R] (t : R) {l r : List Bool}
    (perm : l.Perm r) :
    (l.map (negativeMismatchFactor t)).prod = (r.map (negativeMismatchFactor t)).prod := by
  have complementary :
      negativeMismatchFactor t true = 1 - negativeMismatchFactor t false := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [negativeMismatchFactor]
  have comm (a b : Bool) : Commute (negativeMismatchFactor t a) (negativeMismatchFactor t b) := by
    cases a <;> cases b
    · exact Commute.refl _
    · rw [complementary]
      exact (Commute.one_right _).sub_right (Commute.refl _)
    · rw [complementary]
      exact ((Commute.one_right _).sub_right (Commute.refl _)).symm
    · exact Commute.refl _
  have pairwise (bits : List Bool) : (bits.map (negativeMismatchFactor t)).Pairwise Commute := by
    induction bits with
    | nil => simp
    | cons head tail ih =>
      rw [List.map_cons, List.pairwise_cons]
      refine ⟨fun b hb => ?_, ih⟩
      obtain ⟨bit, _, rfl⟩ := List.mem_map.mp hb
      exact comm head bit
  exact (perm.map _).prod_eq' (pairwise l)

/-- A reciprocal fourth-change numerator that vanishes at minus one lies
in the span of two explicitly factored polynomials. -/
theorem reciprocal_two_polynomial_basis (a b c : ℤ)
    (zero : -a + b - c + b - a = 0) :
    (a : ℤ[X]) * (Polynomial.X + Polynomial.X ^ 5) +
        (b : ℤ[X]) * (Polynomial.X ^ 2 + Polynomial.X ^ 4) +
        (c : ℤ[X]) * Polynomial.X ^ 3 =
      Polynomial.X * (1 + Polynomial.X) ^ 2 *
        ((a : ℤ[X]) * (1 - Polynomial.X) ^ 2 + (b : ℤ[X]) * Polynomial.X) := by
  have hc : c = 2 * (b - a) := by omega
  rw [hc]
  push_cast
  ring

end WangSorting.QuartetFirstStrip
