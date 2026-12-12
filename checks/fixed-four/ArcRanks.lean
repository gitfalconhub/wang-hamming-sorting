import CrossingCount
import SortedDown

/-! Convert the crossing identity to a bound by ranks of up-step levels. -/
namespace WangSorting.ArcRanks
open Finset WangSorting.CrossingCount WangSorting.SortedDown
set_option maxHeartbeats 2000000

def idx (I : Finset ℕ) := I.orderEmbOfFin (show I.card = I.card from rfl)
def levels (H : ℕ → ℤ) (I : Finset ℕ) (n i : ℕ) : ℤ :=
  if h : i < I.card then H (idx I ⟨i,h⟩) - H n else 0

theorem at_index (H : ℕ → ℤ) (I : Finset ℕ) (n : ℕ) (i : Fin I.card) :
    levels H I n i.val = H (idx I i) - H n := by
  simp [levels]

theorem indexed (I : Finset ℕ) (f : ℕ → ℤ) :
    (∑ i : Fin I.card, f (idx I i)) = ∑ i ∈ I, f i := by
  have h : univ.image (idx I) = I := by unfold idx; simp
  exact (sum_image (f := f) (idx I).injective.injOn).symm.trans
    (congrArg (fun s => ∑ i ∈ s, f i) h)

theorem up_hit (H : ℕ → ℤ) (n : ℕ) (step : path H n)
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n)
    (x : ℤ) (lo : H a ≤ x) (hi : x < H b) :
    ∃ i : Fin (ups H n).card, levels H (ups H n) n i.val = x-H n := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst a; omega
  | succ b ih =>
    have ab : a ≤ b := by
      by_contra h
      have e : a = b+1 := by omega
      rw [e] at lo
      omega
    by_cases c : x < H b
    · exact ih ab (by omega) c
    have d := step b hb
    unfold isUp at d
    have t : b ∈ ups H n :=
      mem_filter.mpr ⟨mem_range.mpr hb, by unfold isUp; omega⟩
    have e : b ∈ Set.range (idx (ups H n)) := by
      unfold idx
      rw [range_orderEmbOfFin]
      exact t
    obtain ⟨i,ei⟩ := e
    exact ⟨i, by rw [at_index,ei]; omega⟩

theorem up_ranks (H : ℕ → ℤ) (n : ℕ) (step : path H n) (hd : H n-H 0 < 0) :
    ∃ ρ : Equiv.Perm (Fin (ups H n).card),
      ∀ i j : Fin (ups H n).card, i < j →
        arc H n (idx (ups H n) i) (idx (ups H n) j) ≤ rankGap ρ i j ∧
        arc H n (idx (ups H n) j) (idx (ups H n) i) ≤ rankGap ρ i j := by
  let I := ups H n
  let Y := levels H I n
  let F := fun i : Fin I.card => Y i.val
  let ρ := (Tuple.sort F).symm
  have ord : ∀ i j : Fin I.card, Y i.val < Y j.val → ρ i < ρ j := by
    intro i j h
    by_contra! v
    have bad := Tuple.monotone_sort F v
    simp only [Function.comp_apply, ρ, Equiv.apply_symm_apply] at bad
    exact (not_lt_of_ge bad) h
  refine ⟨ρ,?_⟩
  intro i j hij
  have hlt : idx I i < idx I j := (idx I).strictMono hij
  have mem : ∀ i : Fin I.card, idx I i < n := by
    intro u
    have h : idx I u ∈ I := orderEmbOfFin_mem _ _ _
    exact mem_range.mp (mem_filter.mp h).1
  have ei : Y i.val = H (idx I i)-H n := at_index _ _ _ _
  have ej : Y j.val = H (idx I j)-H n := at_index _ _ _ _
  have a : Y j.val - Y i.val ≤ rankGap ρ i j + 0 := by
    apply rank_interval Y ρ ord i j 0 le_rfl
    intro x hx hy
    right
    have z := up_hit H n step (idx I i) (idx I j) hlt.le (mem j).le (x+H n)
      (by omega) (by omega)
    rw [add_sub_cancel_right] at z
    exact z
  have b : Y i.val - Y j.val ≤ rankGap ρ j i + (H 0-H n) := by
    apply rank_interval Y ρ ord j i (H 0-H n) (by omega)
    intro x hx hy
    by_cases u : x < 0
    · right
      have z := up_hit H n step (idx I j) n (mem j).le le_rfl (x+H n)
        (by omega) (by omega)
      rw [add_sub_cancel_right] at z
      exact z
    by_cases t : x < H 0-H n
    · exact .inl ⟨by omega,t⟩
    right
    have z := up_hit H n step 0 (idx I i) (Nat.zero_le _) (mem i).le (x+H n)
      (by omega) (by omega)
    rw [add_sub_cancel_right] at z
    exact z
  have r : rankGap ρ j i = rankGap ρ i j := abs_sub_comm _ _
  rw [r] at b
  change arc H n (idx I i) (idx I j) ≤ rankGap ρ i j ∧ arc H n (idx I j) (idx I i) ≤ rankGap ρ i j
  unfold arc
  rw [if_neg (not_le.mpr hlt), if_pos hlt.le]
  omega

theorem half (H : ℕ → ℤ) (n : ℕ) (I : Finset ℕ) (h : ℤ) (hh : 0 ≤ h)
    (hd : H n - H 0 < 0) :
    total H n h I = ∑ j : Fin I.card, ∑ i : Fin I.card,
      if i < j then hit h (arc H n (idx I i) (idx I j)) +
        hit h (arc H n (idx I j) (idx I i)) else 0 := by
  let f := fun i j : Fin I.card => hit h (arc H n (idx I i) (idx I j))
  have d : ∀ i, f i i = 0 := by
    intro i
    unfold f arc hit
    rw [if_pos le_rfl, if_neg (by omega)]
  have c : ∀ i j, f i j = (if i < j then f i j else 0) + (if j < i then f i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with a|a|a
    · simp [a,not_lt.mpr a.le]
    · subst i; simp [d]
    simp [a,not_lt.mpr a.le]
  have u : total H n h I = ∑ i, ∑ j, f i j := by
    unfold total
    rw [← indexed I]
    apply sum_congr rfl
    intro i _
    exact (indexed I (fun j => hit h (arc H n (idx I i) j))).symm
  rw [u]
  calc
    _ = ∑ i, ∑ j, ((if i < j then f i j else 0) + (if j < i then f i j else 0)) :=
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => c i j
    _ = _ := by
      simp_rw [sum_add_distrib]
      rw [sum_comm (f := fun i j => if i < j then f i j else 0), ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      split <;> simp [f]

def triangle (b : ℕ) (q h : ℤ) :=
  ∑ j ∈ range b, ∑ i ∈ range j, hit h (q+(i:ℤ)+1)

theorem up_bound (H : ℕ → ℤ) (n : ℕ) (step : path H n)
    (h : ℤ) (hh : 0 ≤ h) (hd : H n-H 0 < 0) :
    total H n h (ups H n) ≤ triangle (ups H n).card 0 h := by
  obtain ⟨ρ,r⟩ := up_ranks H n step hd
  rw [half _ _ _ _ hh hd]
  unfold triangle
  simp_rw [zero_add]
  rw [← rank_sum (ups H n).card ρ (hit h)]
  apply sum_le_sum
  intro j _
  apply sum_le_sum
  intro i _
  by_cases t : i < j
  · rw [if_pos t, if_pos t]
    obtain ⟨u,v⟩ := r i j t
    have e : arc H n (idx (ups H n) i) (idx (ups H n) j) +
        arc H n (idx (ups H n) j) (idx (ups H n) i) = H n - H 0 := by
      have ij := (idx (ups H n)).strictMono t
      unfold arc
      rw [if_neg (not_le.mpr ij),if_pos ij.le]
      ring
    unfold hit
    split_ifs <;> omega
  rw [if_neg t,if_neg t]

theorem triangle_step (b : ℕ) (q h : ℤ) :
    triangle (b+1) (q-1) h = triangle b q h + (b:ℤ)*hit h q := by
  unfold triangle
  rw [sum_range_succ']
  simp only [range_zero, sum_empty, add_zero]
  rw [show (b:ℤ)*hit h q = ∑ _i ∈ range b, hit h q by simp]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [sum_range_succ', Nat.cast_zero, add_zero, sub_add_cancel]
  apply congrArg (· + hit h q)
  apply sum_congr rfl
  intro j _
  congr 1
  omega

theorem triangle_shift (a b : ℕ) (q h : ℤ) (hq : q < 0) (hh : 0 ≤ h)
    (e : q = (b:ℤ)-a) :
    triangle a q h = triangle b 0 h + if h=0 then (b:ℤ) else 0 := by
  induction a generalizing q with
  | zero => omega
  | succ a ih =>
    rw [show q = q+1-1 by omega, triangle_step]
    by_cases t : q+1 = 0
    · have f : a = b := by omega
      rw [t,f]
      unfold hit
      split_ifs <;> omega
    rw [ih (q+1) (by omega) (by omega), show hit h (q+1) = 0 from if_neg (by omega),
      mul_zero,add_zero]

theorem down_bound (H : ℕ → ℤ) (n : ℕ) (step : path H n)
    (h : ℤ) (hh : 0 ≤ h) (hd : H n-H 0 < 0) :
    total H n h (downs H n) ≤ triangle (downs H n).card (H n-H 0) h := by
  rw [directed_count H n step h hh hd, triangle_shift _ _ _ _ hd hh (drift_count H n step)]
  exact add_le_add_left (up_bound H n step h hh hd) _

def loss (Q h v : ℤ) := hit h v + hit h (-Q-v)
def actualLoss (Q q h : ℤ) (Y : ℕ → ℤ) (a : ℕ) :=
  ∑ j ∈ range a, ∑ i ∈ range j, loss Q h (q+Y i-Y j)
def groupedLoss (Q q h : ℤ) (a : ℕ) :=
  ∑ j ∈ range a, ∑ i ∈ range j, loss Q h (q+(i:ℤ)+1)

theorem neg_local (H : ℕ → ℤ) (n : ℕ) (step : path H n) (Q q h : ℤ)
    (hq : q = H n - H 0) (lo : -Q ≤ q) (Y : ℕ → ℤ)
    (arr : ∀ i : Fin (downs H n).card, Y i.val = H (idx (downs H n) i+1)-H 0)
    (i j : Fin (downs H n).card) (hij : i < j) :
    loss Q h (q+Y i.val-Y j.val) ≤
    hit h (arc H n (idx (downs H n) i) (idx (downs H n) j)) +
    hit h (arc H n (idx (downs H n) j) (idx (downs H n) i)) := by
  let I := downs H n
  have d : ∀ u : Fin I.card, Y u.val = H (idx I u)-1-H 0 := by
    intro u
    have t : idx I u ∈ I := orderEmbOfFin_mem _ _ _
    obtain ⟨a,b⟩ := mem_filter.mp t
    rw [arr u]
    exact congrArg (fun x => x-H 0) ((step _ (mem_range.mp a)).resolve_left b)
  have dt := d i
  have ds := d j
  have r := (idx I).strictMono hij
  change _ ≤ hit h (arc H n (idx I i) (idx I j)) + hit h (arc H n (idx I j) (idx I i))
  unfold arc
  rw [if_neg (not_le.mpr r), if_pos r.le]
  unfold loss hit
  split_ifs <;> omega

theorem single_threshold (H : ℕ → ℤ) (n : ℕ) (step : path H n) (Q q h : ℤ)
    (hq : q = H n - H 0) (lo : -Q ≤ q) (hi : q < 0) (hh : 0 ≤ h) (Y : ℕ → ℤ)
    (arr : ∀ i : Fin (downs H n).card, Y i.val = H (idx (downs H n) i+1)-H 0) :
    actualLoss Q q h Y (downs H n).card ≤ groupedLoss Q q h (downs H n).card := by
  have r : groupedLoss Q q h (downs H n).card = triangle (downs H n).card q h := by
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    unfold loss
    rw [show hit h (-Q-(q+(i:ℤ)+1)) = 0 from if_neg (by omega), add_zero]
  rw [r]
  have a := down_bound H n step h hh (by omega)
  rw [← hq] at a
  refine le_trans ?_ a
  rw [half H n _ _ hh (by omega)]
  unfold actualLoss
  rw [← triangle_range (downs H n).card (fun i j => loss Q h (q+Y i-Y j))]
  apply sum_le_sum
  intro j _
  apply sum_le_sum
  intro i _
  by_cases t : i < j
  · rw [if_pos t, if_pos t]
    exact neg_local H n step Q q h hq lo Y arr i j t
  rw [if_neg t,if_neg t]

end WangSorting.ArcRanks
