import LowerTelescope
import Mathlib.Data.Fin.Tuple.Sort

/-! Nonnegative terminal height. Convert time-ordered down-step pairs to
unordered rank pairs, allowing repeated heights and missing levels. -/
namespace WangSorting.SortedDown

open Finset WangSorting.LowerTelescope
set_option maxHeartbeats 1200000

def rankGap {a : ℕ} (ρ : Equiv.Perm (Fin a)) (i j : Fin a) : ℤ :=
  |((ρ i).val : ℤ) - ((ρ j).val : ℤ)|

theorem rank_pos {a : ℕ} (ρ : Equiv.Perm (Fin a)) (i j : Fin a) (hij : i < j) :
    1 ≤ rankGap ρ i j := by
  have ne : ρ i ≠ ρ j := ρ.injective.ne (ne_of_lt hij)
  unfold rankGap
  rcases lt_or_gt_of_ne ne with h|h
  · rw [abs_of_nonpos (by omega)]
    omega
  · rw [abs_of_nonneg (by omega)]
    omega

/-- Rank distance controls the height difference if only levels in [0,d)
may be missing on the open interval. The distinguished range can be empty. -/
theorem rank_interval {a : ℕ} (Y : ℕ → ℤ) (ρ : Equiv.Perm (Fin a))
    (ordered : ∀ i j : Fin a, Y i.val < Y j.val → ρ i < ρ j)
    (i j : Fin a) (d : ℤ) (hd : 0 ≤ d)
    (cover : ∀ x : ℤ, Y i.val < x → x < Y j.val →
      (0 ≤ x ∧ x < d) ∨ ∃ k : Fin a, Y k.val = x) :
    Y j.val - Y i.val ≤ rankGap ρ i j + d := by
  by_cases h : Y i.val < Y j.val
  · have ord := ordered i j h
    have sub : Ioo (Y i.val) (Y j.val) ⊆
        Ico (0 : ℤ) d ∪ (Ioo (ρ i) (ρ j)).image (fun r => Y (ρ.symm r).val) := by
      intro x hx
      obtain ⟨lo,hi⟩ := mem_Ioo.mp hx
      rcases cover x lo hi with hc|⟨k,hk⟩
      · exact mem_union_left _ (mem_Ico.mpr hc)
      · apply mem_union_right
        apply mem_image.mpr
        refine ⟨ρ k,mem_Ioo.mpr ⟨ordered i k (by omega),ordered k j (by omega)⟩,?_⟩
        simpa only [Equiv.symm_apply_apply] using hk
    have bound := (card_le_card sub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
    rw [Int.card_Ioo, Int.card_Ico, Fin.card_Ioo] at bound
    unfold rankGap
    rw [abs_of_nonpos (by omega)]
    omega
  · unfold rankGap
    have ht := abs_nonneg (((ρ i).val : ℤ) - ((ρ j).val : ℤ))
    omega

/-- Every intermediate integral height is attained during a descent. -/
theorem level_hit (Y : ℕ → ℤ) (a : ℕ) (down : ∀ i, i+1 < a → Y i ≤ Y (i+1)+1)
    (s t : ℕ) (hst : s ≤ t) (ht : t < a) (x : ℤ) (hsx : x ≤ Y s) (hxt : Y t ≤ x) :
    ∃ k : Fin a, Y k.val = x := by
  induction t with
  | zero =>
    have e : s = 0 := by omega
    subst s
    exact ⟨⟨0,ht⟩,show Y 0 = x by omega⟩
  | succ t ih =>
    by_cases h : Y (t+1) = x
    · exact ⟨⟨t+1,ht⟩,h⟩
    have v := down t ht
    have hs : s ≤ t := by
      by_contra hn
      have e : s = t+1 := by omega
      subst s
      omega
    exact ih hs (by omega) (by omega)

/-- A descent misses no levels. On a rise only levels 0 through q−1
can be absent from the list of down-steps. -/
theorem rank_permutation (Y : ℕ → ℤ) (a : ℕ) (q : ℤ) (hq : 0 ≤ q)
    (start : 0 < a → 0 ≤ Y 0) (stop : 0 < a → Y (a-1) ≤ q)
    (down : ∀ i, i+1 < a → Y i ≤ Y (i+1)+1) :
    ∃ ρ : Equiv.Perm (Fin a), ∀ i j : Fin a, i < j →
      -(rankGap ρ i j + q) ≤ Y i.val - Y j.val ∧ Y i.val - Y j.val ≤ rankGap ρ i j := by
  let F := fun i : Fin a => Y i.val
  let ρ := (Tuple.sort F).symm
  have ordered : ∀ i j : Fin a, Y i.val < Y j.val → ρ i < ρ j := by
    intro i j h
    by_contra! hn
    have bad := Tuple.monotone_sort F hn
    simp only [Function.comp_apply, ρ, Equiv.apply_symm_apply] at bad
    exact (not_lt_of_ge bad) h
  refine ⟨ρ,?_⟩
  intro i j hij
  constructor
  · have bound : Y j.val - Y i.val ≤ rankGap ρ i j + q := by
      apply rank_interval Y ρ ordered i j q hq
      intro x lo hi
      by_cases h : x < 0
      · exact .inr (level_hit Y a down 0 i.val (by omega) i.isLt x
          (le_trans (by omega) (start (by omega))) lo.le)
      by_cases e : x < q
      · exact .inl ⟨by omega,e⟩
      exact .inr (level_hit Y a down j.val (a-1) (by omega) (by omega)
        x hi.le (le_trans (stop (by omega)) (by omega)))
    omega
  · have bound : Y i.val - Y j.val ≤ rankGap ρ j i + 0 := by
      apply rank_interval Y ρ ordered j i 0 le_rfl
      intro x lo hi
      exact .inr (level_hit Y a down i.val j.val (by omega) j.isLt x hi.le lo.le)
    unfold rankGap at *
    rwa [abs_sub_comm, add_zero] at bound

/-- Replace a triangular sum on Fin a with the same sum in natural indices. -/
theorem triangle_range (a : ℕ) (f : ℕ → ℕ → ℤ) :
    (∑ j : Fin a, ∑ i : Fin a, if i < j then f i.val j.val else 0) =
      ∑ j ∈ range a, ∑ i ∈ range j, f i j := by
  have one (j : Fin a) :
      (∑ i : Fin a, if i < j then f i.val j.val else 0) =
        ∑ i ∈ range j.val, f i j.val := by
    have e : (range a).filter (fun i => i < j.val) = range j.val := by
      ext i
      simp only [mem_filter, mem_range]
      omega
    rw [← e, sum_filter]
    exact Fin.sum_univ_eq_sum_range (fun i => if i < j.val then f i j.val else 0) a
  simp_rw [one]
  exact Fin.sum_univ_eq_sum_range (fun j => ∑ i ∈ range j, f i j) a

/-- Doubling an unordered sum gives the full off-diagonal matrix sum. -/
theorem rank_twice (a : ℕ) (ρ : Equiv.Perm (Fin a)) (f : ℤ → ℤ) :
    2 * (∑ j : Fin a, ∑ i : Fin a, if i < j then f (rankGap ρ i j) else 0) =
      ∑ j : Fin a, ∑ i : Fin a, if i = j then 0 else f (rankGap ρ i j) := by
  have e : (∑ j : Fin a, ∑ i : Fin a, if i < j then f (rankGap ρ i j) else 0) =
      ∑ j : Fin a, ∑ i : Fin a, if j < i then f (rankGap ρ j i) else 0 :=
    sum_comm
  rw [two_mul]
  conv_lhs => rhs; rw [e]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have sym : rankGap ρ j i = rankGap ρ i j := abs_sub_comm _ _
  rw [sym]
  split_ifs <;> omega

/-- Rank gaps with multiplicity, independent of the order of the list. -/
theorem rank_sum (a : ℕ) (ρ : Equiv.Perm (Fin a)) (f : ℤ → ℤ) :
    (∑ j : Fin a, ∑ i : Fin a, if i < j then f (rankGap ρ i j) else 0) =
      ∑ j ∈ range a, ∑ i ∈ range j, f ((i:ℤ)+1) := by
  let idρ := Equiv.refl (Fin a)
  have e : (∑ j : Fin a, ∑ i : Fin a, if i < j then f (rankGap ρ i j) else 0) =
      ∑ j : Fin a, ∑ i : Fin a, if i < j then f (rankGap idρ i j) else 0 := by
    apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
    rw [rank_twice,rank_twice]
    rw [← Equiv.sum_comp ρ (fun j => ∑ i : Fin a, if i = j then 0 else f (rankGap idρ i j))]
    apply sum_congr rfl
    intro j _
    rw [← Equiv.sum_comp ρ (fun i => if i = ρ j then 0 else f (rankGap idρ i (ρ j)))]
    simp only [Equiv.apply_eq_iff_eq]
    rfl
  rw [e]
  let g := fun i j : ℕ => f |(i:ℤ) - (j:ℤ)|
  change (∑ j : Fin a, ∑ i : Fin a, if i < j then g i.val j.val else 0) = _
  rw [triangle_range]
  apply sum_congr rfl
  intro j _
  rw [← sum_range_reflect (fun i => f ((i:ℤ)+1)) j]
  apply sum_congr rfl
  intro i hi
  have lt := mem_range.mp hi
  unfold g
  rw [abs_of_nonpos (by omega)]
  congr 1
  omega

/-- A tie admits the additional refund D(q)−D(q+1), because every
nontrivial rank gap is at least one. -/
theorem sorted_tie (m c q l u : ℤ) (hm : 2*c+1 ≤ m) (hc : 0 ≤ c)
    (hq : 0 ≤ q) (hl : 1 ≤ l) (lo : -(l+q) ≤ u) (hi : u ≤ l) (r : ℤ)
    (refund : r ≤ if u = 0 then D m c q - D m c (q+1) else 0) :
    D m c (q+l) + r ≤ D m c (q+u) := by
  by_cases he : u = 0
  · rw [if_pos he] at refund
    rw [he,add_zero]
    have h := sorted_term m c q l 1 hm hc (by omega) (by omega) hq
    omega
  rw [if_neg he] at refund
  have h := sorted_term m c q l u hm hc (by omega) (by omega) hq
  omega

/-- A general refund can be booked on equal-level pairs, independently
of the tie-breaking in the sorted list. -/
theorem pairs_with_refund (m c Q q : ℤ) (Y : ℕ → ℤ) (a : ℕ)
    (hm : m = Q+2*c+1) (hQ : 0 ≤ Q) (hc : 0 ≤ c) (hq : 0 ≤ q)
    (start : 0 < a → 0 ≤ Y 0) (stop : 0 < a → Y (a-1) ≤ q)
    (down : ∀ i, i+1 < a → Y i ≤ Y (i+1)+1)
    (r : ℕ → ℕ → ℤ) (refund : ∀ i j, i < j → j < a →
      r i j ≤ if Y i = Y j then D m c q - D m c (q+1) else 0) :
    rankCost m c q a + (∑ j ∈ range a, ∑ i ∈ range j, r i j) ≤
      pairCost m c q Y a := by
  obtain ⟨ρ,ord⟩ := rank_permutation Y a q hq start stop down
  have reindex : rankCost m c q a =
      ∑ j : Fin a, ∑ i : Fin a, if i < j then D m c (q + rankGap ρ i j) else 0 := by
    unfold rankCost
    simp_rw [add_assoc q (_ : ℤ) 1]
    exact (rank_sum a ρ (fun l => D m c (q+l))).symm
  unfold pairCost
  rw [reindex, ← triangle_range a r,
    ← triangle_range a (fun i j => D m c (q+Y i-Y j)), ← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hij : i < j
  · simp only [if_pos hij, add_sub_assoc]
    obtain ⟨lo,hi⟩ := ord i j hij
    apply sorted_tie m c q _ _ (by omega) hc hq (rank_pos ρ i j hij) lo hi
    simp only [sub_eq_zero]
    exact refund _ _ hij j.isLt
  simp only [if_neg hij,add_zero,le_refl]

/-- Inequality (3) for every nonnegative terminal height, including c=0
and the empty and singleton down-step lists. -/
theorem sorted_down (m c Q q : ℤ) (Y : ℕ → ℤ) (a : ℕ)
    (hm : m = Q+2*c+1) (hQ : 0 ≤ Q) (hc : 0 ≤ c) (hq : 0 ≤ q)
    (start : 0 < a → 0 ≤ Y 0) (stop : 0 < a → Y (a-1) ≤ q)
    (down : ∀ i, i+1 < a → Y i ≤ Y (i+1)+1) :
    rankCost m c q a ≤ pairCost m c q Y a := by
  have bound := sorted_term m c q 1 0 (by omega) hc (by omega) (by omega) hq
  rw [add_zero] at bound
  have h := pairs_with_refund m c Q q Y a hm hQ hc hq start stop down
    (fun _ _ => 0) (by intro i j _ _; split_ifs <;> omega)
  simpa only [sum_const_zero,add_zero] using h

/-- Number of down-step arrivals at height zero. -/
def zeroCount (Y : ℕ → ℤ) (a : ℕ) :=
  ∑ i ∈ range a, if Y i = 0 then (1:ℤ) else 0

theorem zero_pairs (Y : ℕ → ℤ) (a : ℕ) (r : ℤ) :
    (∑ j ∈ range a, ∑ i ∈ range j, if Y i = 0 ∧ Y j = 0 then r else 0) =
      r * (zeroCount Y a * (zeroCount Y a - 1) / 2) := by
  induction a with
  | zero => simp [zeroCount]
  | succ a ih =>
    have step : zeroCount Y (a+1) = zeroCount Y a + (if Y a = 0 then 1 else 0) :=
      sum_range_succ _ _
    rw [sum_range_succ,ih,step]
    by_cases h : Y a = 0
    · have e : (∑ i ∈ range a, if Y i = 0 ∧ Y a = 0 then r else 0) =
          r * zeroCount Y a := by
        unfold zeroCount
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        simp only [h, and_true, mul_ite, mul_one, mul_zero]
      rw [e,if_pos h, ← mul_add]
      congr 1
      rw [show (zeroCount Y a + 1) * (zeroCount Y a + 1 - 1) =
        zeroCount Y a * (zeroCount Y a - 1) + 2 * zeroCount Y a by ring]
      omega
    · simp [h]

/-- Explicit equal-zero savings in the form used for offsets zero and one. -/
theorem sorted_down_zero (m c Q q : ℤ) (Y : ℕ → ℤ) (a : ℕ)
    (hm : m = Q+2*c+1) (hQ : 0 ≤ Q) (hc : 0 ≤ c) (hq : 0 ≤ q)
    (start : 0 < a → 0 ≤ Y 0) (stop : 0 < a → Y (a-1) ≤ q)
    (down : ∀ i, i+1 < a → Y i ≤ Y (i+1)+1) :
    rankCost m c q a + (D m c q - D m c (q+1)) *
      (zeroCount Y a * (zeroCount Y a - 1) / 2) ≤ pairCost m c q Y a := by
  rw [← zero_pairs]
  apply pairs_with_refund m c Q q Y a hm hQ hc hq start stop down
  intro i j _ _
  have bound := sorted_term m c q 1 0 (by omega) hc (by omega) (by omega) hq
  rw [add_zero] at bound
  split_ifs <;> omega

/-- End-to-end comparison of the negative-arrival expression with the
grouped column for c ≥ 2, given the grouped slope identity. -/
theorem sorted_down_column (m c Q q : ℤ) (Y : ℕ → ℤ) (a : ℕ)
    (hm : m = Q+2*c+1) (hQ : 0 ≤ Q) (hc : 2 ≤ c) (hq : 0 ≤ q)
    (start : 0 < a → 0 ≤ Y 0) (stop : 0 < a → Y (a-1) ≤ q)
    (down : ∀ i, i+1 < a → Y i ≤ Y (i+1)+1)
    (X : ℤ → ℤ) (step : ∀ r, q ≤ r → X (r+1)-X r = slope m c r + L m c r) :
    fromNegative m c q Y a X ≤ X (q+(a:ℤ)) :=
  lower_column m c q a hc (by omega) (by omega) X Y step
    (sorted_down m c Q q Y a hm hQ (by omega) hq start stop down)

end WangSorting.SortedDown
