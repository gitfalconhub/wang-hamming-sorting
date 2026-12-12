import DenseOffset
/-! A column comparison for every height path with unit upward steps,
starting at zero and staying at least -Q. No bound on length or surplus. -/
namespace WangSorting.DenseColumn
open WangSorting.ShiftedSites WangSorting.DenseOffset
open Finset
set_option maxHeartbeats 2400000

theorem hit_level (H : ℕ → ℤ) (rise : ∀ i, H (i+1) ≤ H i + 1)
    (a b : ℕ) (hab : a < b) (x : ℤ) (lo : H a < x) (hi : x < H b) :
    ∃ i ∈ Ico (a+1) b, H i = x := by
  induction b with
  | zero => omega
  | succ b ih =>
    have t := rise b
    have ab : a < b := by
      by_contra h
      have v : a = b := by omega
      rw [v] at lo
      omega
    by_cases e : H b = x
    · exact ⟨b, mem_Ico.mpr ⟨by omega, by omega⟩, e⟩
    obtain ⟨i,h,u⟩ := ih (by omega) (by omega)
    obtain ⟨_,_⟩ := mem_Ico.mp h
    exact ⟨i, mem_Ico.mpr ⟨by omega, by omega⟩,u⟩

theorem cover_levels (H : ℕ → ℤ) (rise : ∀ i, H (i+1) ≤ H i + 1)
    (a b : ℕ) (hab : a < b) (n : ℕ) (level : ℕ → ℤ)
    (hlev : ∀ i ∈ range n, H a < level i ∧ level i < H b) (inj : Function.Injective level)
    (f : ℤ → ℤ) (nn : ∀ i ∈ Ico (a+1) b, 0 ≤ f (H i)) :
    ∑ i ∈ range n, f (level i) ≤ ∑ i ∈ Ico (a+1) b, f (H i) := by
  classical
  have h : ∀ i ∈ range n, ∃ j ∈ Ico (a+1) b, H j = level i :=
    fun i hi => hit_level H rise a b hab (level i) (hlev i hi).1 (hlev i hi).2
  choose! ind hmem hv using h
  have hinj : Set.InjOn ind ↑(range n) := by
    intro i hi j hj e
    apply inj
    rw [← hv i hi, ← hv j hj, e]
  have sub : (range n).image ind ⊆ Ico (a+1) b := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact hmem i hi
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => nn i hi))
  rw [sum_image hinj]
  exact le_of_eq (sum_congr rfl (fun i hi => by rw [hv i hi]))

def fee (m k p r q : ℤ) := missing4 m (p-r+q+k)

theorem fee_nonneg (m k p r q : ℤ) (hm : 1 ≤ m) : 0 ≤ fee m k p r q := by
  unfold fee missing4
  exact sub_nonneg.mpr (WangSorting.PairChord.four_cap _ _ (by omega))

def spend (H : ℕ → ℤ) (m k : ℤ) (j b : ℕ) :=
  (∑ i ∈ Ico 1 j, if 0 < H i then fee m k (H i) (H j) (H b) else 0) +
  (∑ i ∈ Ico (j+1) b, if 0 < H j then 0 else fee m k (H j) (H i) (H b))

theorem after_spend (H : ℕ → ℤ) (h0 : H 0 = 0) (rise : ∀ i, H (i+1) ≤ H i + 1)
    (m k : ℤ) (hm : 1 ≤ m) (hk : 1 ≤ k) (j b : ℕ) (hj : 0 < j) (hb : j < b) :
    raw m k (H j) (H b) - spend H m k j b ≤ charge m k (H j) (H b) := by
  let p := H j
  let q := H b
  have pos₁ : ∀ x, 0 ≤ if 0 < x then fee m k x p q else 0 := by
    intro x; split; exact fee_nonneg _ _ _ _ _ hm; exact le_rfl
  have pos₂ : ∀ x, 0 ≤ if 0 < p then (0:ℤ) else fee m k p x q := by
    intro x; split; exact le_rfl; exact fee_nonneg _ _ _ _ _ hm
  have x1 := sum_nonneg (s:=Ico 1 j) fun i _ => pos₁ (H i)
  have x2 := sum_nonneg (s:=Ico (j+1) b) fun i _ => pos₂ (H i)
  change raw m k p q - _ ≤ charge m k p q
  unfold spend
  by_cases t : 0 < p
  · have a := cover_levels H rise 0 j hj (p-1).toNat (fun i => (i:ℤ)+1)
      (by intro i hi; rw [mem_range] at hi; change H 0 < (i:ℤ)+1 ∧ (i:ℤ)+1 < p; omega)
      (by intro i j h; dsimp at h; omega) (fun x => if 0 < x then fee m k x p q else 0)
      (fun i _ => pos₁ (H i))
    have e : (∑ i ∈ range (p-1).toNat,
        if 0 < (i:ℤ)+1 then fee m k ((i:ℤ)+1) p q else 0) =
        ∑ i ∈ range (p-1).toNat, missing4 m (q-p+k+(i:ℤ)+1) := by
      apply sum_congr rfl
      intro i _
      rw [if_pos (by omega : 0 < (i:ℤ)+1)]
      unfold fee; congr 1; ring
    rw [e] at a
    exact (sub_le_sub_left (a.trans (le_add_of_nonneg_right x2)) _).trans
      (pos_exact m k p q hm hk t).le
  by_cases u : p < q
  · have a := cover_levels H rise j b hb (q-p-1).toNat (fun i => q-(i:ℤ)-1)
      (by intro i hi; rw [mem_range] at hi; change p < q-(i:ℤ)-1 ∧ q-(i:ℤ)-1 < q; omega)
      (by intro i j h; dsimp at h; omega) (fun x => if 0 < p then 0 else fee m k p x q)
      (fun i _ => pos₂ (H i))
    have e : (∑ i ∈ range (q-p-1).toNat,
        if 0 < p then 0 else fee m k p (q-(i:ℤ)-1) q) =
        ∑ i ∈ range (q-p-1).toNat, missing4 m (p+k+(i:ℤ)+1) := by
      apply sum_congr rfl
      intro i _
      rw [if_neg t]
      unfold fee; congr 1; ring
    rw [e] at a
    exact (sub_le_sub_left (a.trans (le_add_of_nonneg_left x1)) _).trans
      (neg_exact m k p q hm hk (by omega) u).le
  rw [charge, if_neg t, if_neg u]
  exact sub_le_self _ (add_nonneg x1 x2)

theorem swap_earlier (b : ℕ) (f : ℕ → ℕ → ℤ) :
    (∑ j ∈ Ico 1 b, ∑ i ∈ Ico (j+1) b, f j i) =
      ∑ i ∈ Ico 1 b, ∑ j ∈ Ico 1 i, f j i := by
  calc
    _ = ∑ j ∈ Ico 1 b, ∑ i ∈ Ico 1 b, if j < i then f j i else 0 := by
      apply sum_congr rfl
      intro j hj
      rw [← sum_filter]
      have e : (Ico 1 b).filter (fun i => j < i) = Ico (j+1) b := by
        ext i; simp only [mem_filter, mem_Ico]; omega
      rw [e]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      obtain ⟨_,_⟩ := mem_Ico.mp hi
      rw [← sum_filter]
      have e : (Ico 1 b).filter (fun j => j < i) = Ico 1 i := by
        ext j; simp only [mem_filter, mem_Ico]; omega
      rw [e]

theorem spend_total (H : ℕ → ℤ) (m k : ℤ) (b : ℕ) :
    (∑ j ∈ Ico 1 b, spend H m k j b) =
      ∑ j ∈ Ico 1 b, ∑ i ∈ Ico 1 j, fee m k (H i) (H j) (H b) := by
  unfold spend
  rw [sum_add_distrib, swap_earlier b
    (fun j i => if 0 < H j then 0 else fee m k (H j) (H i) (H b)), ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split <;> simp

theorem cost (H : ℕ → ℤ) (h0 : H 0 = 0) (rise : ∀ i, H (i+1) ≤ H i + 1)
    (m k : ℤ) (hm : 1 ≤ m) (hk : 1 ≤ k) (b : ℕ) (hb : 1 ≤ b) (hq : 1-m-2*k ≤ H b) :
    price m k (H b) + (∑ j ∈ Ico 1 b, charge m k (H j) (H b)) ≤ goal m k b := by
  have g := cover_levels H rise 0 b hb (H b-1).toNat (fun i => (i:ℤ)+1)
    (by intro i hi; rw [mem_range] at hi; simp only [h0]; omega)
    (by intro i j h; dsimp at h; omega)
    (fun x => 4*m-charge m k x (H b))
    (fun i _ => sub_nonneg.mpr (charge_cap _ _ _ _ hm hk hq))
  have s : (∑ i ∈ range (H b-1).toNat, (4*m-charge m k ((i:ℤ)+1) (H b))) =
      ∑ _i ∈ range (H b-1).toNat, 4*m := by
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    rw [rising_zero m k _ _ hm hk (by omega) (by omega), sub_zero]
  rw [s, sum_sub_distrib, sum_const, sum_const, card_range, Nat.card_Ico,
    nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hb, Nat.cast_one] at g
  by_cases u : 1 ≤ H b
  · rw [pos_price _ _ _ hm hk u]
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ H b-1)] at g
    unfold goal
    linarith only [g]
  have v := low_price m k _ hm hk (by omega) hq
  rw [show (H b-1).toNat = 0 by omega, Nat.cast_zero] at g
  unfold goal at v ⊢
  linarith only [v,g]

def column (H : ℕ → ℤ) (m k : ℤ) (b : ℕ) :=
  price m k (H b) + ((∑ j ∈ Ico 1 b, raw m k (H j) (H b)) -
      ∑ j ∈ Ico 1 b, ∑ i ∈ Ico 1 j, fee m k (H i) (H j) (H b))

theorem column_le (H : ℕ → ℤ) (h0 : H 0 = 0) (rise : ∀ i, H (i+1) ≤ H i + 1)
    (m k : ℤ) (hm : 1 ≤ m) (hk : 1 ≤ k) (b : ℕ) (hb : 1 ≤ b) (hq : 1-m-2*k ≤ H b) :
    column H m k b ≤ goal m k b := by
  unfold column
  rw [← spend_total, ← sum_sub_distrib]
  refine le_trans ?_ (cost H h0 rise m k hm hk b hb hq)
  apply add_le_add_right
  apply sum_le_sum
  intro j hj
  exact after_spend H h0 rise m k hm hk j b (mem_Ico.mp hj).1 (mem_Ico.mp hj).2

theorem sorted_row (m k : ℤ) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (j b : ℕ) (hj : 1 ≤ j) (hb : j < b) :
    raw m k j b = ∑ i ∈ Ico 1 j, fee m k i j b := by
  have e := pos_exact m k j b hm hk (by omega)
  rw [rising_zero m k _ _ hm hk (by omega) (by omega)] at e
  rw [sub_eq_zero.mp e]
  apply sum_nbij' (fun i => i+1) (fun i => i-1)
  · intro i hi
    rw [mem_range] at hi
    rw [mem_Ico]
    omega
  · intro i hi
    obtain ⟨_,_⟩ := mem_Ico.mp hi
    rw [mem_range]
    omega
  · intro i _
    omega
  · intro i hi
    obtain ⟨_,_⟩ := mem_Ico.mp hi
    omega
  · intro i _
    unfold fee
    congr 1
    omega

theorem sorted_column (m k : ℤ) (hm : 1 ≤ m) (hk : 1 ≤ k) (b : ℕ) (hb : 1 ≤ b) :
    column (fun i => (i:ℤ)) m k b = goal m k b := by
  have e : (∑ j ∈ Ico 1 b, raw m k j b) =
      ∑ j ∈ Ico 1 b, ∑ i ∈ Ico 1 j, fee m k i j b :=
    sum_congr rfl fun j hj => sorted_row m k hm hk j b (mem_Ico.mp hj).1 (mem_Ico.mp hj).2
  unfold column
  rw [e, sub_self, add_zero, pos_price m k (b:ℤ) hm hk (by omega)]

def increment (H : ℕ → ℤ) (m k : ℤ) (w : ℕ) :=
  ∑ b ∈ Ico 1 w, column H m k b

theorem dense_increment (H : ℕ → ℤ) (h0 : H 0 = 0) (rise : ∀ i, H (i+1) ≤ H i + 1)
    (m k : ℤ) (hm : 1 ≤ m) (hk : 1 ≤ k) (w : ℕ)
    (bound : ∀ i ∈ Ico 1 w, 1-m-2*k ≤ H i) :
    increment H m k w ≤ increment (fun i => (i:ℤ)) m k w := by
  apply sum_le_sum
  intro b hb
  rw [sorted_column m k hm hk b (mem_Ico.mp hb).1]
  exact column_le H h0 rise m k hm hk b (mem_Ico.mp hb).1 (bound b hb)

end WangSorting.DenseColumn
