import DenseColumn
import TransitionColumn

/-! Offset c = 0 with a negative terminal height. The allocation of each
quadruple is the same as in DenseColumn. Here a positive height of one
may leave two units of residual charge after the telescoping. -/
namespace WangSorting.ZeroNegative

open Finset WangSorting.ShiftedSites WangSorting.DenseOffset
  WangSorting.DenseColumn WangSorting.TransitionColumn
set_option maxHeartbeats 1800000

theorem eta_four (m x : ℤ) : eta m x ≤ 4 := by
  simpa only [WangSorting.LowerTelescope.N, sub_zero] using
    WangSorting.LowerTelescope.cap m 0 x

theorem earlier_bound (m p q : ℤ) (hm : 3 ≤ m) (hp : 0 < p) :
    raw m 0 p q -
      (∑ i ∈ range (p-1).toNat, missing4 m (q-p+(i:ℤ)+1)) ≤ 10 := by
  have e := cancel_all_radii m 0 p q (by omega)
  simp only [sub_zero] at e
  unfold raw
  simp only [add_zero]
  linarith only [e, K_pos m p (by omega) (by omega),
    eta_four m (q-p), eta_four m q]

theorem later_bound (m p q : ℤ) (hm : 3 ≤ m) (h : p < q) :
    raw m 0 p q -
      (∑ i ∈ range (q-p-1).toNat, missing4 m (p+(i:ℤ)+1)) ≤ 10 := by
  have e := all_radii_bracket m 0 p q
  simp only [sub_zero] at e
  unfold raw
  simp only [add_zero]
  rw [successive_levels, show p+((q-p-1).toNat:ℤ) = q-1 by omega]
  linarith only [e, decomposition m p, decomposition m (q-p),
    K_pos m (q-p) (by omega) (by omega), eta_four m p, eta_four m q]

theorem middle_bound (m p q : ℤ) (hq : 2-m ≤ q) (hp : p ≤ 0) (h : q ≤ p) :
    raw m 0 p q ≤ 11 := by
  have e := triple m 0 p q
  simp only [sub_zero] at e
  unfold raw
  simp only [add_zero]
  linarith only [e, K_low m p hp, K_low m (q-p) (by omega),
    K_low m (1-m-q) (by omega)]

theorem row_bound (H : ℕ → ℤ) (h0 : H 0 = 0) (rise : ∀ i, H (i+1) ≤ H i + 1)
    (m : ℤ) (hm : 3 ≤ m) (j b : ℕ) (hj : 0 < j) (hb : j < b)
    (hq : 2-m ≤ H b) :
    raw m 0 (H j) (H b) - spend H m 0 j b ≤ 11 := by
  let p := H j
  let q := H b
  have first : ∀ x, 0 ≤ if 0 < x then fee m 0 x p q else 0 := by
    intro x; split; exact fee_nonneg _ _ _ _ _ (by omega); exact le_rfl
  have second : ∀ x, 0 ≤ if 0 < p then (0:ℤ) else fee m 0 p x q := by
    intro x; split; exact le_rfl; exact fee_nonneg _ _ _ _ _ (by omega)
  have x1 := sum_nonneg (s:=Ico 1 j) fun i _ => first (H i)
  have x2 := sum_nonneg (s:=Ico (j+1) b) fun i _ => second (H i)
  change raw m 0 p q - _ ≤ 11
  unfold spend
  by_cases t : 0 < p
  · have a := cover_levels H rise 0 j hj (p-1).toNat (fun i => (i:ℤ)+1)
      (by intro i hi; rw [mem_range] at hi; change H 0 < (i:ℤ)+1 ∧ (i:ℤ)+1 < p; omega)
      (by intro i l h; dsimp at h; omega) (fun x => if 0 < x then fee m 0 x p q else 0)
      (fun i _ => first (H i))
    have e : (∑ i ∈ range (p-1).toNat,
        if 0 < (i:ℤ)+1 then fee m 0 ((i:ℤ)+1) p q else 0) =
        ∑ i ∈ range (p-1).toNat, missing4 m (q-p+(i:ℤ)+1) := by
      apply sum_congr rfl
      intro i _
      rw [if_pos (by omega : 0 < (i:ℤ)+1)]
      unfold fee; congr 1; omega
    rw [e] at a
    exact (sub_le_sub_left (a.trans (le_add_of_nonneg_right x2)) _).trans
      ((earlier_bound m p q hm t).trans (by decide))
  by_cases u : p < q
  · have a := cover_levels H rise j b hb (q-p-1).toNat (fun i => q-(i:ℤ)-1)
      (by intro i hi; rw [mem_range] at hi; change p < q-(i:ℤ)-1 ∧ q-(i:ℤ)-1 < q; omega)
      (by intro i l h; dsimp at h; omega) (fun x => if 0 < p then 0 else fee m 0 p x q)
      (fun i _ => second (H i))
    have e : (∑ i ∈ range (q-p-1).toNat,
        if 0 < p then 0 else fee m 0 p (q-(i:ℤ)-1) q) =
        ∑ i ∈ range (q-p-1).toNat, missing4 m (p+(i:ℤ)+1) := by
      apply sum_congr rfl
      intro i _
      rw [if_neg t]
      unfold fee; congr 1; omega
    rw [e] at a
    exact (sub_le_sub_left (a.trans (le_add_of_nonneg_left x1)) _).trans
      ((later_bound m p q hm u).trans (by decide))
  exact (sub_le_self _ (add_nonneg x1 x2)).trans
    (middle_bound m p q hq (by omega) (by omega))

theorem grouped_lower (m : ℤ) (hm : 3 ≤ m) (b : ℕ) (hb : 1 ≤ b) :
    ((b:ℤ)-1)*11 ≤ grouped m 0 b := by
  induction b, hb using Nat.le_induction with
  | base =>
    have e : Ico (0:ℤ) 1 = {0} := by
      ext i
      simp only [mem_Ico,mem_singleton]
      omega
    rw [Nat.cast_one, grouped, e, sum_singleton,
      WangSorting.TransitionCosts.reverse_empty m 0 1 (by omega)]
    norm_num [WangSorting.LowerTelescope.E₀,E]
    omega
  | succ n hn ih =>
    have step := grouped_step m 0 n
    rw [WangSorting.TransitionCosts.rate_zero m _ (by omega) (by omega)] at step
    have tail : WangSorting.LowerTelescope.L m 0 n = if n=1 then 1 else 0 := by
      unfold WangSorting.LowerTelescope.L T R
      split_ifs <;> omega
    rw [tail] at step
    rw [Nat.cast_succ]
    split_ifs at step <;> omega

theorem zero_negative (H : ℕ → ℤ) (h0 : H 0 = 0) (rise : ∀ i, H (i+1) ≤ H i + 1)
    (m : ℤ) (hm : 3 ≤ m) (b : ℕ) (hb : 1 ≤ b) (hq : 2-m ≤ H b) (hn : H b < 0) :
    WangSorting.DenseColumn.column H m 0 b ≤ WangSorting.TransitionColumn.grouped m 0 b := by
  have price_eq : price m 0 (H b) = 0 := by
    unfold price E
    split_ifs <;> omega
  unfold column
  rw [price_eq, zero_add, ← spend_total, ← sum_sub_distrib]
  calc
    _ ≤ ∑ _j ∈ Ico 1 b, (11:ℤ) := by
      apply sum_le_sum
      intro j hj
      obtain ⟨hj1,hjb⟩ := mem_Ico.mp hj
      exact row_bound H h0 rise m hm j b hj1 hjb hq
    _ ≤ _ := by
      rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hb, Nat.cast_one]
      exact grouped_lower m hm b hb

end WangSorting.ZeroNegative
