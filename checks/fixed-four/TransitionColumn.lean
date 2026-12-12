import SortedDown
import TransitionCosts

/-! The lower-column comparison when q ≥ 0. The grouped price includes both
orientations at every integer endpoint. The rate proof uses the path
hypotheses only for the pair estimate and does not constrain ties. -/
namespace WangSorting.TransitionColumn

open Finset WangSorting.LowerTelescope WangSorting.SortedDown WangSorting.TransitionCosts
set_option maxHeartbeats 1600000

noncomputable def grouped (m c r : ℤ) :=
  price m c r + ((∑ i ∈ Finset.Ico (0:ℤ) r, (L m c i + 2*N m c i)) -
    (∑ i ∈ Finset.Ico r (0:ℤ), (L m c i + 2*N m c i)) -
    (L m c 0 + 2*N m c 0)) + (r-1)*N m c r

/-- Signed sums from zero have the same forward difference at every integer. -/
theorem signed_step (f : ℤ → ℤ) (r : ℤ) :
    ((∑ i ∈ Ico 0 (r+1), f i) - (∑ i ∈ Ico (r+1) 0, f i)) -
      ((∑ i ∈ Ico 0 r, f i) - (∑ i ∈ Ico r 0, f i)) = f r := by
  by_cases h : 0 ≤ r
  · have e : Ico 0 (r+1) = insert r (Ico 0 r) := by
      ext x
      simp only [mem_Ico,mem_insert]
      omega
    have e' : Ico (r+1) 0 = Ico r 0 := by
      ext x
      simp only [mem_Ico]
      omega
    rw [e,e',sum_insert (by simp)]
    ring
  have e : Ico r 0 = insert r (Ico (r+1) 0) := by
    ext x
    simp only [mem_Ico,mem_insert]
    omega
  have e' : Ico 0 (r+1) = Ico 0 r := by
    ext x
    simp only [mem_Ico]
    omega
  rw [e,e',sum_insert (by simp)]
  ring

theorem grouped_step (m c r : ℤ) :
    grouped m c (r+1) - grouped m c r = rate m c r + L m c r := by
  unfold grouped rate
  linarith only [signed_step (fun i => L m c i + 2*N m c i) r]

/-- Exact difference between grouped columns, with the triangular rank
cost already subtracted. No height, offset or sign hypothesis is needed. -/
theorem grouped_sum (m c q : ℤ) (a : ℕ) :
    grouped m c (q+(a:ℤ)) = grouped m c q +
      (∑ i ∈ range a, rate m c (q+(i:ℤ))) + (a:ℤ)*L m c q - rankCost m c q a := by
  induction a with
  | zero => simp [rankCost]
  | succ a ih =>
    have e : rankCost m c q (a+1) =
        rankCost m c q a + (L m c q - L m c (q+(a:ℤ))) := by
      unfold rankCost
      rw [sum_range_succ, one_rank]
    rw [e, sum_range_succ, Nat.cast_succ, ← add_assoc q (a:ℤ) 1]
    linarith only [ih, grouped_step m c (q+(a:ℤ))]

/-- With a pair budget in hand the signed exchange formula reduces
the whole comparison to a sum of rates. -/
theorem grouped_compare (m c q : ℤ) (Y : ℕ → ℤ) (a : ℕ)
    (budget : (∑ i ∈ range a, cost m c q (Y i)) + rankCost m c q a ≤
      (∑ i ∈ range a, rate m c (q+(i:ℤ))) + pairCost m c q Y a) :
    fromNegative m c q Y a (grouped m c) ≤ grouped m c (q+(a:ℤ)) := by
  unfold fromNegative
  rw [grouped_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  unfold cost at budget
  linarith only [budget]

/-- If a uniform rate bound works after the first two entries,
only their combined value is needed. -/
theorem rate_tail (m c k e : ℤ) (a : ℕ) (ha : 2 ≤ a)
    (base : 2*k + e ≤ rate m c 0 + rate m c 1)
    (tail : ∀ r, 2 ≤ r → k ≤ rate m c r) :
    k * (a:ℤ) + e ≤ ∑ i ∈ range a, rate m c (i:ℤ) := by
  induction a, ha using Nat.le_induction with
  | base =>
    norm_num [sum_range_succ]
    linarith only [base]
  | succ n hn ih =>
    rw [sum_range_succ,Nat.cast_succ]
    linarith only [ih,tail n (by omega)]

theorem zero_nonneg (Y : ℕ → ℤ) (a : ℕ) : 0 ≤ zeroCount Y a := by
  unfold zeroCount
  apply sum_nonneg
  intro i _
  split_ifs <;> omega

/-- The total cost has a two-valued majorant according to whether the
arrival height is zero. -/
theorem zero_split (m c A B : ℤ) (Y : ℕ → ℤ) (a : ℕ)
    (bound : ∀ y, cost m c 0 y ≤ if y = 0 then A else B) :
    (∑ i ∈ range a, cost m c 0 (Y i)) ≤
      A * zeroCount Y a + B * ((a:ℤ) - zeroCount Y a) := by
  calc
    _ ≤ ∑ i ∈ range a, ((A-B)*(if Y i=0 then (1:ℤ) else 0) + B) := by
      apply sum_le_sum
      intro i _
      have h := bound (Y i)
      by_cases e : Y i = 0
      · rw [if_pos e] at h ⊢
        linarith only [h]
      rw [if_neg e] at h ⊢
      linarith only [h]
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const,card_range,nsmul_eq_mul]
      unfold zeroCount
      ring

/-- Reduce each small case to the two costs, the rate floor, and the
equal-pair reserve. The parameter R is the exact saving per zero pair. -/
theorem small_case (m c A B k e R : ℤ) (Y : ℕ → ℤ) (a : ℕ) (ha : 2 ≤ a)
    (costs : ∀ y, cost m c 0 y ≤ if y = 0 then A else B)
    (base : 2*k + e ≤ rate m c 0 + rate m c 1)
    (tail : ∀ r, 2 ≤ r → k ≤ rate m c r)
    (saving : D m c 0 - D m c (0+1) = R)
    (pairs : rankCost m c 0 a + (D m c 0 - D m c (0+1)) *
      (zeroCount Y a * (zeroCount Y a - 1) / 2) ≤ pairCost m c 0 Y a)
    (reserve : ∀ z : ℤ, 0 ≤ z → A*z+B*((a:ℤ)-z) - R*(z*(z-1)/2) ≤ k*a+e) :
    fromNegative m c 0 Y a (grouped m c) ≤ grouped m c (0+(a:ℤ)) := by
  apply grouped_compare
  simp only [zero_add]
  rw [saving] at pairs
  linarith only [pairs, zero_split m c A B Y a costs, rate_tail m c k e a ha base tail,
    reserve _ (zero_nonneg Y a)]

/-- All non-exceptional cases pay the three N terms separately, one rate
per down-step. The pair assumption can come from either endpoint argument. -/
theorem pointwise (m c q : ℤ) (Y : ℕ → ℤ) (a : ℕ)
    (pairs : rankCost m c q a ≤ pairCost m c q Y a)
    (pay : ∀ i : ℕ, i < a → cost m c q (Y i) ≤ rate m c (q+(i:ℤ))) :
    fromNegative m c q Y a (grouped m c) ≤ grouped m c (q+(a:ℤ)) := by
  apply grouped_compare
  exact add_le_add (sum_le_sum fun i hi => pay i (mem_range.mp hi)) pairs

/-- At all endpoints satisfying the lower height condition the ordinary
pointwise estimate works for c ≥ 2, and also for c = 1 when m ≥ 5. -/
theorem large_rate (m c q : ℤ) (Y : ℕ → ℤ) (a : ℕ)
    (hm : 2*c+1 ≤ m) (hc : 1 ≤ c) (hm' : 5 ≤ m) (hq : 2 ≤ q-c+m)
    (pairs : rankCost m c q a ≤ pairCost m c q Y a) :
    fromNegative m c q Y a (grouped m c) ≤ grouped m c (q+(a:ℤ)) := by
  apply pointwise m c q Y a pairs
  intro i _
  have h : 12 ≤ rate m c (q+(i:ℤ)) := by
    by_cases hs : c = 1
    · subst c
      rw [rate_one _ _ (by omega) (by omega)]
      split_ifs <;> omega
    unfold rate
    rw [reverse_empty m c (q+(i:ℤ)+1) (by omega),reverse_empty m c (q+(i:ℤ)) (by omega)]
    exact slope_lower m c (q+(i:ℤ)) (by omega) hm (by omega)
  unfold cost
  linarith only [h,cap m c (Y i),cap m c q,cap m c (q-Y i)]

/-- The four shortfall cases at the zero endpoint. The first two rates
are combined before distributing the equal-height savings. -/
theorem shortfalls (m c : ℤ) (Y : ℕ → ℤ) (a : ℕ) (ha : 2 ≤ a)
    (small : (c=0 ∧ (m=1 ∨ m=2)) ∨ (c=1 ∧ (m=3 ∨ m=4)))
    (pairs : rankCost m c 0 a + (D m c 0 - D m c (0+1)) *
      (zeroCount Y a * (zeroCount Y a - 1) / 2) ≤ pairCost m c 0 Y a) :
    fromNegative m c 0 Y a (grouped m c) ≤ grouped m c (0+(a:ℤ)) := by
  rcases small with ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl|rfl⟩
  · apply small_case 1 0 6 4 4 2 2 Y a ha _ (by decide) _ (by decide) pairs
    · exact fun z hz => (equal_reserve a z hz).1
    · intro y
      simpa using zero_cost 1 y le_rfl
    · intro r h
      rw [rate_zero _ _ (by omega) (by omega)]
      split_ifs <;> omega
  · apply small_case 2 0 9 7 8 0 5 Y a ha _ (by decide) _ (by decide) pairs
    · intro z hz
      have e := (equal_reserve a z hz).2.1 (by omega)
      omega
    · intro y
      simpa using zero_cost 2 y (by decide)
    · intro r h
      rw [rate_zero _ _ (by omega) (by omega)]
      split_ifs <;> omega
  · apply small_case 3 1 12 10 10 2 3 Y a ha _ (by decide) _ (by decide) pairs
    · exact fun z hz => (equal_reserve a z hz).2.2.1
    · intro y
      simpa using one_cost 3 y le_rfl
    · intro r h
      rw [rate_one _ _ (by omega) (by omega)]
      split_ifs <;> omega
  · apply small_case 4 1 12 11 11 1 4 Y a ha _ (by decide) _ (by decide) pairs
    · exact fun z hz => (equal_reserve a z hz).2.2.2
    · intro y
      simpa using one_cost 4 y (by decide)
    · intro r h
      rw [rate_one _ _ (by omega) (by omega)]
      split_ifs <;> omega

/-- Positive endpoints are paid term by term even at the transition offsets. -/
theorem positive_rate (m c q y r : ℤ) (hm : 2*c+1 ≤ m)
    (hc : c=0 ∨ c=1) (hq : 1 ≤ q) (hr : q ≤ r) :
    cost m c q y ≤ rate m c r := by
  rcases hc with rfl|rfl
  · rw [rate_zero _ _ (by omega) (by omega)]
    by_cases h : m=1
    · subst m
      have u := cost_balanced q y hq
      split_ifs <;> omega
    have u := cost_zero m q y hq
    split_ifs <;> omega
  rw [rate_one _ _ (by omega) (by omega)]
  have u := cost_one m q y hq
  split_ifs <;> omega

/-- Full lower-column sign at a nonnegative endpoint, with no assumed
rate identity or rank bound. The input is the down-step level list. -/
theorem nonnegative_column (m c Q q : ℤ) (Y : ℕ → ℤ) (a : ℕ)
    (hm : m = Q+2*c+1) (hQ : 0 ≤ Q) (hc : 0 ≤ c) (hq : 0 ≤ q)
    (start : 0 < a → 0 ≤ Y 0) (stop : 0 < a → Y (a-1) ≤ q)
    (down : ∀ i, i+1 < a → Y i ≤ Y (i+1)+1) :
    fromNegative m c q Y a (grouped m c) ≤ grouped m c (q+(a:ℤ)) := by
  have pairs := sorted_down m c Q q Y a hm hQ hc hq start stop down
  by_cases big : 1 ≤ c ∧ 5 ≤ m
  · exact large_rate m c q Y a (by omega) big.1 big.2 (by omega) pairs
  have ht : c=0 ∨ c=1 := by omega
  by_cases pos : 1 ≤ q
  · apply pointwise m c q Y a pairs
    exact fun i _ => positive_rate m c q (Y i) _ (by omega) ht pos (by omega)
  have eq : q=0 := by omega
  subst q
  by_cases ex : 2 ≤ a ∧ ((c=0 ∧ (m=1 ∨ m=2)) ∨ (c=1 ∧ (m=3 ∨ m=4)))
  · exact shortfalls m c Y a ex.1 ex.2
      (sorted_down_zero m c Q 0 Y a hm hQ hc hq start stop down)
  apply pointwise m c 0 Y a pairs
  intro i hi
  rcases ht with rfl|rfl
  · have raw := zero_cost m (Y i) (by omega)
    rw [rate_zero _ _ (by omega) (by omega)]
    split_ifs at raw ⊢ <;> omega
  have raw := one_cost m (Y i) (by omega)
  rw [rate_one _ _ (by omega) (by omega)]
  split_ifs at raw ⊢ <;> omega

end WangSorting.TransitionColumn
