import ColumnExchange
import NegativePairs
import DenseColumn
import ArrivalShape

/-! Match chronological sums on the physical path with the indexed sums. -/
namespace WangSorting.ColumnReindex
open Finset WangSorting.ArcRanks WangSorting.CrossingCount WangSorting.ColumnExchange
open WangSorting.SortedDown WangSorting.LowerTelescope WangSorting.TransitionColumn
set_option maxHeartbeats 2400000
noncomputable section

theorem full_minus (H : ℕ → ℤ) (n : ℕ) (h0 : H 0 = 0) (h1 : H 1 = 1) :
    minus H 1 n = downs H n := by
  ext j
  by_cases t : j = 0
  · subst j
    have u : isUp H 0 := by change H 1 = H 0+1; omega
    constructor
    · intro hj
      exact False.elim ((mem_filter.mp hj).2 u)
    · intro hj
      exact False.elim ((mem_filter.mp hj).2 u)
  simp only [minus,downs,mem_filter,mem_Ico,mem_range]
  simp [show 1 ≤ j by omega]

theorem on_down (H : ℕ → ℤ) (n : ℕ) (h0 : H 0 = 0) (h1 : H 1 = 1)
    (Y : ℕ → ℤ) (arr : ∀ i : Fin (downs H n).card, Y i.val = H (idx (downs H n) i+1)-H 0)
    (f : ℤ → ℤ) :
    (∑ i ∈ minus H 1 n, f (H (i+1))) = ∑ i ∈ range (downs H n).card, f (Y i) := by
  rw [full_minus H n h0 h1, ← indexed (downs H n),
    ← Fin.sum_univ_eq_sum_range (fun i => f (Y i)) (downs H n).card]
  apply sum_congr rfl
  intro i _
  rw [arr i,h0,sub_zero]

theorem pair_down (H : ℕ → ℤ) (n : ℕ) (h0 : H 0 = 0) (h1 : H 1 = 1)
    (Y : ℕ → ℤ) (arr : ∀ i : Fin (downs H n).card, Y i.val = H (idx (downs H n) i+1)-H 0)
    (m c q : ℤ) :
    feeDown H n m c q = pairCost m c q Y (downs H n).card := by
  unfold feeDown pairCost
  rw [full_minus H n h0 h1, ← indexed (downs H n),
    ← triangle_range (downs H n).card (fun i j => D m c (q+Y i-Y j))]
  apply sum_congr rfl
  intro j _
  let t := idx (downs H n) j
  have hj : t ∈ downs H n := orderEmbOfFin_mem _ _ _
  have lt := mem_range.mp (mem_filter.mp hj).1
  have eq : (downs H n).filter (fun i => i < t) = minus H 1 t := by
    rw [full_minus _ _ h0 h1]
    ext i
    by_cases u : isUp H i <;> simp [downs, u]
    omega
  rw [← eq, sum_filter, ← indexed (downs H n)]
  apply sum_congr rfl
  intro i _
  rw [arr i,arr j,h0,sub_zero,sub_zero]
  simp only [t,OrderEmbedding.lt_iff_lt]

theorem from_down (H : ℕ → ℤ) (n : ℕ) (step : path H n) (hn : 1 ≤ n)
    (h0 : H 0 = 0) (h1 : H 1 = 1) (Y : ℕ → ℤ)
    (arr : ∀ i : Fin (downs H n).card, Y i.val = H (idx (downs H n) i+1)-H 0)
    (m c : ℤ) : column H n m c (H n) =
      fromNegative m c (H n) Y (downs H n).card (grouped m c) := by
  rw [exchange H n step hn m c _ h1 rfl]
  unfold downColumn fromNegative
  rw [pair_down H n h0 h1 Y arr,
    on_down H n h0 h1 Y arr (fun y => N m c y + N m c (H n) + N m c (H n-y) + L m c (H n))]

theorem negative_sign (H : ℕ → ℤ) (n : ℕ) (step : path H n) (hn : 1 ≤ n)
    (h0 : H 0 = 0) (h1 : H 1 = 1) (m c Q : ℤ) (e : m = Q+2*c+1)
    (hc : 1 ≤ c) (lo : 1-Q ≤ H n) (hi : H n < 0) :
    column H n m c (H n) ≤ grouped m c (ups H n).card := by
  let Y := levels H (downs H n) 0
  have arr : ∀ i : Fin (downs H n).card, (Y i.val-1) = H (idx (downs H n) i+1)-H 0 := by
    intro i
    have t : idx (downs H n) i ∈ downs H n := orderEmbOfFin_mem _ _ _
    have u := (step _ (mem_range.mp (mem_filter.mp t).1)).resolve_left (mem_filter.mp t).2
    unfold Y
    rw [at_index,u]
    ring
  rw [from_down H n step hn h0 h1 (fun i => Y i-1) arr]
  by_cases h : c = 1
  · subst c
    exact WangSorting.NegativePairs.one_negative H n step m Q (H n) (by omega)
      (by omega) lo hi (fun i => Y i-1) arr (grouped m 1) (fun r _ => grouped_step m 1 r)
  exact WangSorting.NegativePairs.negative_column H n step m Q c (H n) e (by omega)
    (by omega) (by omega) hi (fun i => Y i-1) arr (grouped m c) (fun r _ => grouped_step m c r)
theorem positive_sign (H : ℕ → ℤ) (n : ℕ) (step : path H n) (hn : 1 ≤ n)
    (h0 : H 0 = 0) (h1 : H 1 = 1) (m c Q : ℤ) (e : m = Q+2*c+1)
    (hQ : 0 ≤ Q) (hc : 0 ≤ c) (hi : 0 ≤ H n) :
    column H n m c (H n) ≤ grouped m c (ups H n).card := by
  let Y := levels H (downs H n) 0
  have arr : ∀ i : Fin (downs H n).card, (Y i.val-1) = H (idx (downs H n) i+1)-H 0 := by
    intro i
    have t : idx (downs H n) i ∈ downs H n := orderEmbOfFin_mem _ _ _
    have u := (step _ (mem_range.mp (mem_filter.mp t).1)).resolve_left (mem_filter.mp t).2
    unfold Y
    rw [at_index,u]
    ring
  rw [from_down H n step hn h0 h1 (fun i => Y i-1) arr]
  obtain ⟨start,stop,down⟩ := WangSorting.ArrivalShape.shape H n step hn h0 h1 (fun i => Y i-1) arr
  have dr := drift_count H n step
  rw [show ((ups H n).card : ℤ) = H n+((downs H n).card:ℤ) by omega]
  exact nonnegative_column m c Q (H n) (fun i => Y i-1) (downs H n).card e hQ hc hi
    start stop down

end

end WangSorting.ColumnReindex
