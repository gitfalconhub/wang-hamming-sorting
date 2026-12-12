import ColumnReindex
import ZeroNegative
import SitePath
/-! Identification of the actual indexed column with the path expression.
The four cases of the comparison share the same site sequence. -/
namespace WangSorting.SiteColumns
open WangSorting
open Finset WangSorting.CrossingCount WangSorting.ColumnExchange
open WangSorting.LowerTelescope WangSorting.TransitionColumn
open WangSorting.DenseColumn WangSorting.ShiftedSites
open WangSorting.ColumnReindex
set_option maxHeartbeats 2400000

theorem how_many (H : ℕ → ℤ) (s : ℕ → ℕ) (n b : ℕ)
    (hn : 1 ≤ n) (h0 : H 0 = 0) (h1 : H 1 = 1) (hb : 1 ≤ b)
    (ord : StrictMono s) (img : (Ico 1 b).image s = plus H 1 n) :
    (ups H n).card = b := by
  have root : 0 ∈ ups H n := by
    apply mem_filter.mpr
    exact ⟨mem_range.mpr hn, by change H 1 = H 0+1; omega⟩
  have cut : plus H 1 n = (ups H n).erase 0 := by
    ext i
    by_cases h : isUp H i <;> simp [plus,ups,h]
    omega
  have eq := congrArg card img
  rw [card_image_of_injective _ ord.injective, Nat.card_Ico, cut, card_erase_of_mem root] at eq
  have := card_pos.mpr ⟨0,root⟩
  omega

theorem fees (H site : ℕ → ℤ) (s : ℕ → ℕ) (n b : ℕ)
    (ord : StrictMono s) (img : (Ico 1 b).image s = plus H 1 n)
    (hv : ∀ i ∈ Ico 1 b, H (s i) = site i) (m c q : ℤ) :
    feeUp H n m c q =
      ∑ j ∈ Ico 1 b, ∑ i ∈ Ico 1 j, fee m (-c) (site i) (site j) q := by
  unfold feeUp
  rw [← img, sum_image ord.injective.injOn,
    ← swap_earlier b (fun i j => fee m (-c) (site i) (site j) q)]
  apply sum_congr rfl
  intro i hi
  have suf : plus H (s i+1) n = (plus H 1 n).filter (fun j => s i < j) := by
    ext j
    by_cases h : isUp H j <;> simp [plus,h]
    omega
  have ind : Ico (i+1) b = (Ico 1 b).filter (fun j => i < j) := by
    ext j
    simp only [mem_filter,mem_Ico]
    omega
  rw [suf, ind, sum_filter, sum_filter, ← img, sum_image ord.injective.injOn]
  apply sum_congr rfl
  intro j hj
  simp only [hv _ hi, hv _ hj, ord.lt_iff_lt]
  unfold D fee
  rw [show q+site i-site j-c = site i-site j+q+ -c by ring]

theorem fee_raw (m c p q : ℤ) :
    N m c p + L m c p + N m c q + N m c (q-p) + L m c (q-p) - L m c (q-1) =
      WangSorting.DenseOffset.raw m (-c) p q := by
  unfold WangSorting.DenseOffset.raw L N
  rw [← sub_eq_add_neg, ← sub_eq_add_neg, ← sub_eq_add_neg,
    all_radii_bracket, decomposition, show q-1-c=q-c-1 by ring]
  ring

theorem reindex (H site : ℕ → ℤ) (s : ℕ → ℕ) (n b : ℕ)
    (ord : StrictMono s) (img : (Ico 1 b).image s = plus H 1 n)
    (hv : ∀ i ∈ Ico 1 b, H (s i) = site i) (e : H n = site b) (m c : ℤ) :
    ColumnExchange.column H n m c (H n) = DenseColumn.column site m (-c) b := by
  unfold ColumnExchange.column DenseColumn.column
  rw [e,fees H site s n b ord img hv, ← img, sum_image ord.injective.injOn, ← add_sub_assoc]
  have costeq : WangSorting.TransitionCosts.price m c (site b) =
      WangSorting.DenseOffset.price m (-c) (site b) := by
    unfold WangSorting.TransitionCosts.price WangSorting.DenseOffset.price E₀
    rw [neg_neg, ← sub_eq_add_neg,show 2*c+1-m-site b-c=1-m-(site b-c) by ring]
  rw [costeq]
  congr 2
  apply sum_congr rfl
  intro i hi
  rw [hv i hi, fee_raw]

theorem straight (m c : ℤ) (b : ℕ) (hb : 1 ≤ b) :
    DenseColumn.column (fun i => (i:ℤ)) m (-c) b = grouped m c b := by
  let H : ℕ → ℤ := fun i => (i:ℤ)
  have up : ∀ i, isUp H i := by intro i; simp [isUp,H]
  have pathH : path H b := fun i _ => Or.inl (up i)
  have img : (Ico 1 b).image id = plus H 1 b := by simp [plus,up]
  have empty : (downs H b).card = 0 := by simp [downs,up]
  have arr : ∀ i : Fin (downs H b).card,
      (0:ℤ) = H (ArcRanks.idx (downs H b) i+1)-H 0 :=
    fun i => False.elim (by have := i.isLt; omega)
  rw [← reindex H H id b b strictMono_id img (fun _ _ => rfl) rfl m c,
    from_down H b pathH hb (by simp [H]) (by simp [H]) (fun _ => 0) arr]
  simp [empty,fromNegative,pairCost,H]

/-- The column inequality for every offset. -/
theorem all_columns (site : ℕ → ℤ) (h0 : site 0 = 0)
    (rise : ∀ i, site (i+1) ≤ site i+1) (m c Q : ℤ)
    (hm : 1 ≤ m) (hQ : 0 ≤ Q) (eq : m = Q+2*c+1) (b : ℕ) (hb : 1 ≤ b)
    (lo : min 0 (1-Q) ≤ site b) :
    DenseColumn.column site m (-c) b ≤ DenseColumn.column (fun i => (i:ℤ)) m (-c) b := by
  by_cases k : c ≤ -1
  · rw [sorted_column m (-c) hm (by omega) b hb]
    exact column_le site h0 rise m (-c) hm (by omega) b hb (by omega)
  rw [straight m c b hb]
  by_cases exc : c = 0 ∧ site b < 0
  · obtain ⟨rfl,neg⟩ := exc
    rw [neg_zero]
    exact ZeroNegative.zero_negative site h0 rise m (by omega) b hb (by omega) neg
  obtain ⟨H,s,n,step,hn,H0,H1,ord,img,hv,he⟩ := SitePath.realize site h0 rise b hb
  rw [← reindex H site s n b ord img hv he, ← how_many H s n b hn H0 H1 hb ord img]
  by_cases hi : H n < 0
  · exact negative_sign H n step hn H0 H1 m c Q eq (by omega) (by omega) hi
  exact positive_sign H n step hn H0 H1 m c Q eq hQ (by omega) (by omega)

/-- Comparison of the entire rooted, normalized height increment. -/
theorem all_increments (site : ℕ → ℤ) (h0 : site 0 = 0)
    (rise : ∀ i, site (i+1) ≤ site i+1) (m c Q : ℤ)
    (hm : 1 ≤ m) (hQ : 0 ≤ Q) (eq : m = Q+2*c+1) (w : ℕ)
    (lo : ∀ b ∈ Ico 1 w, min 0 (1-Q) ≤ site b) :
    increment site m (-c) w ≤ increment (fun i => (i:ℤ)) m (-c) w := by
  exact sum_le_sum fun b hb => all_columns site h0 rise m c Q hm hQ eq b
    (mem_Ico.mp hb).1 (lo b hb)

end WangSorting.SiteColumns
