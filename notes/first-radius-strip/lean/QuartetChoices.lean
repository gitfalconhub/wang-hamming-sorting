import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic
import WangSorting.Variation

namespace WangSorting.QuartetChoices

open Finset Polynomial

/-- At a boundary of an effective run, an early change lies in the outgoing
run and a late change lies in the incoming one. A collision can only occur
when a singleton receives a late arrival and an early departure. -/
def compatible (long early : Fin 4 → Bool) : Prop :=
  ∀ i, early (i - 1) = false → early i = true → long i = true

def earlyCount (early : Fin 4 → Bool) : Nat :=
  (univ.filter fun i => early i = true).card

noncomputable def boundaryPolynomial (long : Fin 4 → Bool) : ℤ[X] := by
  classical
  exact ∑ early ∈ univ.filter (compatible long), X ^ earlyCount early

private def consecutiveEarly (start : Fin 4) : Fin 4 → Bool :=
  fun i => decide (i = start ∨ i = start + 1)

private theorem consecutive_count (start : Fin 4) : earlyCount (consecutiveEarly start) = 2 := by
  fin_cases start <;> decide

private theorem consecutive_collision (start i : Fin 4)
    (left : consecutiveEarly start (i - 1) = false)
    (right : consecutiveEarly start i = true) : i = start := by
  revert left right
  fin_cases start <;> fin_cases i <;> decide

theorem boundaryPolynomial_coeff_nonnegative (long : Fin 4 → Bool) (k : Nat) :
    0 ≤ (boundaryPolynomial long).coeff k := by
  classical
  rw [boundaryPolynomial, finsetSum_coeff]
  apply sum_nonneg
  intro early _
  rw [coeff_X_pow]
  split <;> omega

/-- Two consecutive early choices put their only possible collision in the
chosen long run, and therefore contribute one copy of the quadratic term. -/
theorem one_le_boundaryPolynomial_coeff_two (long : Fin 4 → Bool) (i : Fin 4)
    (hi : long i = true) : 1 ≤ (boundaryPolynomial long).coeff 2 := by
  classical
  have member : consecutiveEarly i ∈ univ.filter (compatible long) := by
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    intro j left right
    simpa only [consecutive_collision i j left right] using hi
  rw [boundaryPolynomial, finsetSum_coeff]
  have lower := single_le_sum (f := fun early => (X ^ earlyCount early : ℤ[X]).coeff 2)
    (fun early _ => by rw [coeff_X_pow]; split <;> omega) member
  simpa only [consecutive_count, coeff_X_pow_self] using lower

private def oneEarly (start : Fin 4) : Fin 4 → Bool := fun i => decide (i = start)

private theorem oneEarly_count (start : Fin 4) : earlyCount (oneEarly start) = 1 := by
  fin_cases start <;> decide

private theorem oneEarly_injective : Function.Injective oneEarly := by
  intro a b same
  have point := congrFun same a
  simpa [oneEarly] using point.symm

private theorem one_le_boundaryPolynomial_coeff_zero (long : Fin 4 → Bool) :
    1 ≤ (boundaryPolynomial long).coeff 0 := by
  classical
  let late : Fin 4 → Bool := fun _ => false
  have member : late ∈ univ.filter (compatible long) := by
    simp [late, compatible]
  have count : earlyCount late = 0 := by simp [earlyCount, late]
  rw [boundaryPolynomial, finsetSum_coeff]
  have lower := single_le_sum (f := fun early => (X ^ earlyCount early : ℤ[X]).coeff 0)
    (fun early _ => by rw [coeff_X_pow]; split <;> omega) member
  simpa only [count, coeff_X_pow_self] using lower

private theorem longRuns_le_boundaryPolynomial_coeff_one (long : Fin 4 → Bool) :
    ((univ.filter fun i => long i = true).card : ℤ) ≤ (boundaryPolynomial long).coeff 1 := by
  classical
  let sites := univ.filter fun i => long i = true
  let weight := fun early : Fin 4 → Bool => (X ^ earlyCount early : ℤ[X]).coeff 1
  have subset : sites.image oneEarly ⊆ univ.filter (compatible long) := by
    intro early found
    obtain ⟨i, hi, rfl⟩ := mem_image.mp found
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    intro j _ chosen
    have eq : j = i := by simpa [oneEarly] using chosen
    subst j
    exact (mem_filter.mp hi).2
  rw [boundaryPolynomial, finsetSum_coeff]
  calc
    (sites.card : ℤ) = ∑ i ∈ sites, weight (oneEarly i) := by simp [weight, oneEarly_count]
    _ = ∑ early ∈ sites.image oneEarly, weight early :=
      (sum_image (fun _ _ _ _ eq => oneEarly_injective eq)).symm
    _ ≤ ∑ early ∈ univ.filter (compatible long), weight early := by
      apply sum_le_sum_of_subset_of_nonneg subset
      intro early _ _
      dsimp only [weight]
      rw [coeff_X_pow]
      split <;> omega

/-- The signed first subset layer has no negative coefficients. The one
possible subtraction is the quadratic boundary choice times the marked X. -/
theorem minimal_layer_coeff_nonnegative (long : Fin 4 → Bool)
    (hasLong : ∃ i, long i = true) (subtract : Bool) (k : Nat) :
    0 ≤ (X * boundaryPolynomial long - (if subtract then X ^ 3 else 0)).coeff k := by
  rw [coeff_sub]
  have basic : 0 ≤ (X * boundaryPolynomial long).coeff k := by
    rw [← pow_one (X : ℤ[X]), coeff_X_pow_mul']
    split
    · exact boundaryPolynomial_coeff_nonnegative _ _
    · omega
  cases subtract
  · simpa using basic
  · simp only [↓reduceIte, coeff_X_pow]
    split
    · rename_i eq
      subst k
      obtain ⟨i, hi⟩ := hasLong
      have quad := one_le_boundaryPolynomial_coeff_two long i hi
      rw [← pow_one (X : ℤ[X]), coeff_X_pow_mul]
      all_goals omega
    · omega

/-- The constant and linear boundary choices alone give the advertised lower
bound for the first-layer contribution at a residual radius of at least two. -/
theorem minimal_layer_ball_lower_bound (long : Fin 4 → Bool) (hasLong : ∃ i, long i = true)
    (subtract : Bool) (r : Nat) (radius : 2 ≤ r) :
    ((r - 1 + 3).choose 3 : ℤ) + ((univ.filter fun i => long i = true).card : ℤ) *
        ((r - 2 + 3).choose 3 : ℤ) ≤
      ∑ j ∈ range (r + 1),
        (X * boundaryPolynomial long - (if subtract then X ^ 3 else 0)).coeff j *
          ((r - j + 3).choose 3 : ℤ) := by
  let numerator := X * boundaryPolynomial long - (if subtract then X ^ 3 else 0)
  let weight := fun j : Nat => ((r - j + 3).choose 3 : ℤ)
  have first : 1 ≤ numerator.coeff 1 := by
    have h := one_le_boundaryPolynomial_coeff_zero long
    cases subtract <;> simpa [numerator, coeff_X_mul, coeff_X_pow] using h
  have second : ((univ.filter fun i => long i = true).card : ℤ) ≤ numerator.coeff 2 := by
    have h := longRuns_le_boundaryPolynomial_coeff_one long
    cases subtract <;> simpa [numerator, coeff_X_mul, coeff_X_pow] using h
  have subset : ({1, 2} : Finset Nat) ⊆ range (r + 1) := by
    intro j hj
    simp only [mem_insert, mem_singleton, mem_range] at *
    omega
  calc
    weight 1 + _ * weight 2 ≤ numerator.coeff 1 * weight 1 + numerator.coeff 2 * weight 2 := by
      exact add_le_add (by simpa using mul_le_mul_of_nonneg_right first (by positivity : 0 ≤ weight 1))
        (mul_le_mul_of_nonneg_right second (by positivity))
    _ = ∑ j ∈ ({1, 2} : Finset Nat), numerator.coeff j * weight j := by simp
    _ ≤ ∑ j ∈ range (r + 1), numerator.coeff j * weight j := by
      apply sum_le_sum_of_subset_of_nonneg subset
      intro j _ _
      exact mul_nonneg (minimal_layer_coeff_nonnegative long hasLong subtract j) (by positivity)

/-- Lower change-degree of a sorted trace branch, where p is the number of
runs of each color and a, b count selected peers by color. The first color
also contains the marked factor. -/
def branchOrder (p a b : Nat) (markLarge otherLarge : Bool) : Nat :=
  (if markLarge then 2 + 2 * a else 2 * (p - 1 - a)) +
    (if otherLarge then 2 * b else 2 * (p - b)) +
      (if markLarge = otherLarge then 2 else 0)

theorem empty_subset_branch (p : Nat) (hp : 4 ≤ p) (first second : Bool) :
    branchOrder p 0 0 first second ≤ 4 ↔ first = true ∧ second = true := by
  cases first <;> cases second <;> simp [branchOrder] <;> omega

theorem sparse_subset_branch (p a b : Nat) (positive : 0 < a + b) (sparse : a + b < p - 3)
    (first second : Bool) : 4 < branchOrder p a b first second := by
  cases first <;> cases second <;> simp [branchOrder] <;> omega

theorem minimal_subset_branch (p a b : Nat) (hp : 4 ≤ p) (layer : a + b = p - 3)
    (first second : Bool) :
    branchOrder p a b first second ≤ 4 ↔ first = false ∧ second = true ∧ b = 0 := by
  cases first <;> cases second <;> simp [branchOrder] <;> omega

theorem third_subset_branches (p a b : Nat) (hp : 4 ≤ p) (layer : a + b + 1 = p)
    (first second : Bool) :
    branchOrder p a b first second ≤ 4 ↔
      (first = false ∧ second = true ∧ b ≤ 1) ∨ (first = true ∧ second = false ∧ a = 0) := by
  cases first <;> cases second <;> simp [branchOrder] <;> omega

theorem fourth_subset_branches (p a b : Nat) (hp : 4 ≤ p) (layer : a + b = p)
    (aBound : a < p) (bBound : b ≤ p) (first second : Bool) :
    branchOrder p a b first second ≤ 4 ↔
      (first = false ∧ second = true ∧ b = 1) ∨ (first = true ∧ second = false ∧ a = 0) := by
  cases first <;> cases second <;> simp [branchOrder] <;> omega

theorem fifth_subset_branches (p a b : Nat) (hp : 4 ≤ p) (layer : a + b = p + 1)
    (aBound : a < p) (bBound : b ≤ p) (first second : Bool) :
    branchOrder p a b first second ≤ 4 ↔
      (first = false ∧ second = true ∧ b = 2) ∨ (first = true ∧ second = false ∧ a = 1) := by
  cases first <;> cases second <;> simp [branchOrder] <;> omega

theorem above_fifth_subset_branch (p a b : Nat) (aBound : a < p) (bBound : b ≤ p)
    (above : p + 1 < a + b) (below : a + b + 2 < 2 * p) (first second : Bool) :
    4 < branchOrder p a b first second := by
  cases first <;> cases second <;> simp [branchOrder] <;> omega

/-- A capped profile and a proper radius exclude subset terms that omit at
most one unmarked run. -/
theorem nearly_full_subset_excluded (n d omitted : Nat) (proper : 2*d < n)
    (capped : omitted ≤ d) : d ≤ n - 1 - omitted := by omega

/-- A first-layer set at residual radius two only receives unit extensions. -/
theorem second_layer_unit_charge_le (longRuns : Nat) (positive : 1 ≤ longRuns)
    (atMostFour : longRuns ≤ 4) :
    (4 - longRuns) + (longRuns + 1) ≤ 4 + longRuns := by omega

/-- At larger residual radii an independent extension can charge twice. -/
theorem second_layer_long_charge_le (longRuns : Nat) (positive : 1 ≤ longRuns)
    (atMostFour : longRuns ≤ 4) :
    2 * (4 - longRuns) + (longRuns + 1) ≤ 10 + 4 * longRuns := by omega

private noncomputable def column (flipped : Bool) (bit : Fin 2) (i : Fin 2) : ℤ[X] :=
  if i = bit then 1 else if flipped then 0 else X

private noncomputable def row (flipped : Bool) (bit : Fin 2) (i : Fin 2) : ℤ[X] :=
  if i = bit then 1 else if flipped then -X else 0

/-- At zero mismatch degree the normalized transfers have rank one. This
is the contraction of an outgoing row with the next incoming column. -/
theorem zero_mismatch_boundary (f g : Bool) (a b : Fin 2) :
    (∑ i, row f a i * column g b i) =
      if a = b then (if f && !g then 1 - X ^ 2 else 1)
      else if f = g then (if f then -X else X) else 0 := by
  cases f <;> cases g <;> fin_cases a <;> fin_cases b <;>
    norm_num [row, column, Fin.sum_univ_two] <;> ring

private theorem constant_even_power (n : Nat) :
    ((1 - (X : ℤ[X]) ^ 2) ^ n).coeff 0 = 1 := by
  simp [coeff_zero_eq_eval_zero]

private theorem quadratic_even_power (n : Nat) :
    ((1 - (X : ℤ[X]) ^ 2) ^ n).coeff 2 = -(n : ℤ) := by
  induction n with
  | zero => simp [coeff_one]
  | succ n ih =>
    rw [pow_succ', sub_mul, one_mul, coeff_sub, coeff_X_pow_mul, ih]
    simp [constant_even_power]
    omega

/-- The leading mismatch coefficient of the second subset layer is obtained
from the alternating rank-one product. Its negative contributions come from
isolated flips or exactly one adjacent flipped pair. -/
theorem second_layer_leading_coeff (p e : Nat) :
    (C ((-1 : ℤ) ^ e) * X ^ (2 + 2 * e) * (1 - X ^ 2) ^ (p - 1 - e)).coeff 4 =
      if e = 0 then -((p - 1 : Nat) : ℤ) else if e = 1 then -1 else 0 := by
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  cases e with
  | zero => simp [quadratic_even_power]
  | succ e =>
    cases e with
    | zero => simp [constant_even_power]
    | succ e =>
      simp [show ¬ 2 + 2 * e.succ.succ ≤ 4 by omega]

private theorem quartic_even_power (n : Nat) :
    ((1 - (X : ℤ[X]) ^ 2) ^ n).coeff 4 = (n.choose 2 : ℤ) := by
  induction n with
  | zero => simp [coeff_one]
  | succ n ih =>
    rw [pow_succ', sub_mul, one_mul, coeff_sub, coeff_X_pow_mul, ih, Nat.choose_succ_succ]
    simp [quadratic_even_power]
    omega

/-- The signed rank-one trace gives the leading mismatch coefficient of the
size-`p - 1` layer. -/
theorem third_layer_leading_coeff (p e : Nat) :
    (C ((-1 : ℤ) ^ e) * X ^ (2 * e) * (1 - X ^ 2) ^ (p - e)).coeff 4 =
      if e = 0 then (p.choose 2 : ℤ) else if e = 1 then ((p - 1 : Nat) : ℤ)
      else if e = 2 then 1 else 0 := by
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  cases e with
  | zero => simp [quartic_even_power]
  | succ e =>
    cases e with
    | zero => simp [quadratic_even_power]
    | succ e =>
      cases e with
      | zero => simp [constant_even_power]
      | succ e => simp [show ¬ 2 * e.succ.succ.succ ≤ 4 by omega]

/-- The signed rank-one trace gives the leading loss in the size-`p` layer. -/
theorem fourth_layer_leading_coeff (p e : Nat) (edges : 2 ≤ e) :
    (C ((-1 : ℤ) ^ e) * X ^ (2 * (e - 1)) * (1 - X ^ 2) ^ (p + 1 - e)).coeff 4 =
      if e = 2 then -((p - 1 : Nat) : ℤ) else if e = 3 then -1 else 0 := by
  rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le edges
  cases k with
  | zero =>
    have subEq : p + 1 - 2 = p - 1 := by omega
    simp [quadratic_even_power, subEq]
  | succ k =>
    cases k with
    | zero => simp [constant_even_power]
    | succ k =>
      have above : ¬ 2 * (2 + (k + 1)) ≤ 4 := by omega
      simp [above, show ¬ 2 + k.succ.succ = 3 by omega]

/-- A homogeneous third-layer numerator has a nonnegative series after
division by `(1 - X)^4`, as this factorization exposes. -/
theorem homogeneous_third_layer_factorization (a b : ℤ) :
    C a * (X + X ^ 5) + C b * (X ^ 2 + X ^ 4) + C (2 * b - 2 * a) * X ^ 3 =
      C a * X * (1 - X) ^ 2 * (1 + X) ^ 2 + C b * X ^ 2 * (1 + X) ^ 2 := by
  simp only [map_sub, map_mul, map_ofNat]
  ring

/-- Pair each three-site subset of four switched peers with a different
two-site subset, deleting one selected peer. -/
theorem switched_peer_matching_four :
    ∃ keep : Fin 4 → Finset (Fin 4), Function.Injective keep ∧
      ∀ missed, (keep missed).card = 2 ∧ keep missed ⊆ (univ.erase missed) := by
  let keep : Fin 4 → Finset (Fin 4) := fun i => (univ.erase i).erase (i+1)
  refine ⟨keep, ?_, ?_⟩
  · intro i j equal
    revert equal
    fin_cases i <;> fin_cases j <;> decide
  · intro i
    fin_cases i <;> decide

/-- When the mark switches, there are three peer choices left. Each pair
of selected peers maps to a different one of its members. -/
theorem switched_peer_matching_three :
    ∃ keep : Fin 3 → Finset (Fin 3), Function.Injective keep ∧
      ∀ missed, (keep missed).card = 1 ∧ keep missed ⊆ (univ.erase missed) := by
  let keep : Fin 3 → Finset (Fin 3) := fun i => {i+1}
  refine ⟨keep, ?_, ?_⟩
  · intro i j equal
    revert equal
    fin_cases i <;> fin_cases j <;> decide
  · intro i
    fin_cases i <;> decide

/-- The three incidence bounds for spending the size-`p` losses at the first
radius strip. -/
theorem first_radius_upper_layer_charge (p : Nat) (hp : 4 ≤ p) :
    ((p-1 : Nat) : ℚ) ≤ 4 * (p.choose 2 : ℚ) ∧
      2 + (p : ℚ) / 3 ≤ 4 * ((p-1 : Nat) : ℚ) ∧ 1 + (4 : ℚ) / 3 ≤ 4 := by
  have chooseBound : p - 1 ≤ p.choose 2 := by
    cases p with
    | zero => simp
    | succ n => rw [Nat.choose_succ_succ]; simp
  have chooseCast : ((p-1 : Nat) : ℚ) ≤ (p.choose 2 : ℚ) := by exact_mod_cast chooseBound
  have pCast : (4 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have subCast : ((p-1 : Nat) : ℚ) = (p : ℚ) - 1 := by
    exact Nat.cast_sub (by omega)
  refine ⟨?_, ?_, by norm_num⟩
  · linarith
  · rw [subCast]
    linarith

/-- After flipping sites of an alternating circle, every selected site can
remove two changes except for the incidence shared by adjacent selected sites. -/
theorem alternating_flip_changes {m : Nat} [NeZero m] (y : WangEight.Words.Word m)
    (full : WangSorting.Flips.marks y = univ) (flipped : Finset (Fin m)) :
    (WangSorting.Flips.marks (WangSorting.Flips.flip y flipped)).card + 2 * flipped.card =
      m + 2 * (flipped.filter fun i => i+1 ∈ flipped).card := by
  open WangSorting.Flips in
  let prev := flipped.image (· - 1)
  have prevMem (i : Fin m) : i ∈ prev ↔ i + 1 ∈ flipped := by
    constructor
    · intro h
      obtain ⟨j, hj, heq⟩ := mem_image.mp h
      have same : j = i + 1 := by rw [← heq]; simp
      simpa only [same] using hj
    · intro h
      exact mem_image.mpr ⟨i+1, h, by simp⟩
  have boundary : edgeBoundary flipped = (flipped \ prev) ∪ (prev \ flipped) := by
    ext i
    simp only [edgeBoundary, mem_filter, mem_univ, true_and, mem_union, mem_sdiff, prevMem]
    tauto
  have both : flipped ∩ prev = flipped.filter (fun i => i+1 ∈ flipped) := by
    ext i
    simp only [mem_inter, prevMem, mem_filter]
  have prevSize : prev.card = flipped.card := by
    apply card_image_of_injective
    intro a b equal
    have shifted := congrArg (fun i : Fin m => i+1) equal
    simpa using shifted
  have outCount := card_sdiff_add_card_inter flipped prev
  have inCount := card_sdiff_add_card_inter prev flipped
  rw [inter_comm prev flipped, prevSize] at inCount
  have dis : Disjoint (flipped \ prev) (prev \ flipped) :=
    disjoint_sdiff_self_left.mono_right sdiff_subset
  have changes := flip_variation y flipped
  rw [full, univ_inter, card_univ, Fintype.card_fin] at changes
  rw [boundary, card_union_of_disjoint dis] at changes
  rw [← both]
  omega

/-- A four-change trajectory can pin the effective bits only when its
number of flips is within two of half the alternating circle. -/
theorem alternating_even_change_support {m : Nat} [NeZero m] (y : WangEight.Words.Word m)
    (p s : Nat) (size : m = 2*p) (full : WangSorting.Flips.marks y = univ)
    (flipped : Finset (Fin m))
    (admitted : (WangSorting.Flips.marks (WangSorting.Flips.flip y flipped)).card ≤ 2*s) :
    p ≤ flipped.card + s ∧ flipped.card ≤ p + s := by
  open WangSorting.Flips in
  let other := univ \ flipped
  have edgesEq : edgeBoundary other = edgeBoundary flipped := by
    ext i
    simp only [other, edgeBoundary, mem_filter, mem_univ, true_and, mem_sdiff]
    tauto
  have otherCard : other.card = m - flipped.card := by
    simp [other, card_sdiff_of_subset (subset_univ flipped)]
  have fBound := edgeBoundary_card_le flipped
  have oBound := edgeBoundary_card_le other
  rw [edgesEq, otherCard] at oBound
  have maxCard := card_le_card (subset_univ flipped)
  rw [card_univ, Fintype.card_fin] at maxCard
  have change := flip_variation y flipped
  rw [full, univ_inter, card_univ, Fintype.card_fin] at change
  omega

theorem alternating_four_change_support {m : Nat} [NeZero m] (y : WangEight.Words.Word m)
    (p : Nat) (size : m = 2*p) (full : WangSorting.Flips.marks y = univ)
    (flipped : Finset (Fin m))
    (admitted : (WangSorting.Flips.marks (WangSorting.Flips.flip y flipped)).card ≤ 4) :
    p ≤ flipped.card + 2 ∧ flipped.card ≤ p + 2 :=
  alternating_even_change_support y p 2 size full flipped admitted

/-- Summing a finite assignment of charges exchanges the order of summation. -/
theorem total_charge_le_capacity {A B : Type*} (sources : Finset A) (targets : Finset B)
    (loss : A → ℚ) (capacity : B → ℚ) (charge : A → B → ℚ)
    (paid : ∀ a ∈ sources, loss a = ∑ b ∈ targets, charge a b)
    (budget : ∀ b ∈ targets, (∑ a ∈ sources, charge a b) ≤ capacity b) :
    (∑ a ∈ sources, loss a) ≤ ∑ b ∈ targets, capacity b := by
  calc
    (∑ a ∈ sources, loss a) = ∑ a ∈ sources, ∑ b ∈ targets, charge a b := sum_congr rfl paid
    _ = ∑ b ∈ targets, ∑ a ∈ sources, charge a b := sum_comm
    _ ≤ ∑ b ∈ targets, capacity b := sum_le_sum budget

end WangSorting.QuartetChoices
