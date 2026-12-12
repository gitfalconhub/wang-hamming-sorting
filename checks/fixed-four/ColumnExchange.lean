import TransitionColumn
import CrossingCount
/-! Exact change of variables between sums over up-steps and down-steps.
The first edge is the root and is excluded from the internal up-step sums. -/
namespace WangSorting.ColumnExchange
open Finset WangSorting.LowerTelescope WangSorting.CrossingCount
open WangSorting.TransitionCosts WangSorting.TransitionColumn
set_option maxHeartbeats 2000000
noncomputable section

def plus (H : ℕ → ℤ) (a b : ℕ) := (Ico a b).filter (isUp H)
def minus (H : ℕ → ℤ) (a b : ℕ) := (Ico a b).filter (fun i => ¬isUp H i)

theorem walk (H : ℕ → ℤ) (n : ℕ) (step : path H n) (a b : ℕ)
    (hab : a ≤ b) (hb : b ≤ n) (f F : ℤ → ℤ) (d : ∀ x, F (x+1) - F x = f x) :
    (∑ i ∈ plus H a b, f (H i)) - (∑ i ∈ minus H a b, f (H (i+1))) =
      F (H b) - F (H a) := by
  unfold plus minus
  rw [sum_filter, sum_filter, ← sum_sub_distrib]
  have e : (∑ i ∈ Ico a b, (F (H (i+1))-F (H i))) = F (H b)-F (H a) := by
    have t := sum_range_add_sum_Ico (fun i => (fun j => F (H j)) (i+1) - (fun j => F (H j)) i) hab
    rw [sum_range_sub (fun j => F (H j)), sum_range_sub (fun j => F (H j))] at t
    linarith only [t]
  refine Eq.trans (sum_congr rfl ?_) e
  intro i hi
  have u := step i (lt_of_lt_of_le (mem_Ico.mp hi).2 hb)
  by_cases v : isUp H i
  · rw [if_pos v, if_neg (not_not.mpr v), sub_zero, show H (i+1) = H i+1 from v, d]
  rw [if_neg v, if_pos v, zero_sub]
  have z := d (H (i+1))
  rw [show H (i+1)+1 = H i by have := u.resolve_left v; omega] at z
  linarith only [z]

theorem diffD (m c t : ℤ) : D m c t = L m c (t-1) - L m c t := by
  unfold D L WangSorting.ShiftedSites.missing4
  rw [show t-1-c=t-c-1 by omega]
  exact (WangSorting.ShiftedSites.four_step m (t-c)).symm

theorem after_up (H : ℕ → ℤ) (n : ℕ) (step : path H n) (m c q : ℤ)
    (last : H n = q) (i : ℕ) (hi : i ∈ plus H 1 n) :
    (∑ j ∈ plus H (i+1) n, D m c (q+H i-H j)) -
    (∑ j ∈ minus H (i+1) n, D m c (q+H i-H (j+1))) = L m c (H i)-L m c (q-1) := by
  obtain ⟨h,u⟩ := mem_filter.mp hi
  have g := walk H n step (i+1) n (mem_Ico.mp h).2 le_rfl
    (fun x => D m c (q+H i-x)) (fun x => L m c (q+H i-x))
    (by intro x; rw [diffD,show q+H i-(x+1) = q+H i-x-1 by omega])
  change H (i+1) = H i+1 at u
  rw [last,u,show q+H i-q = H i by omega, show q+H i-(H i+1) = q-1 by omega] at g
  exact g

theorem before_down (H : ℕ → ℤ) (n : ℕ) (step : path H n) (m c q : ℤ)
    (root : H 1 = 1) (j : ℕ) (hj : j ∈ minus H 1 n) :
    (∑ i ∈ plus H 1 j, D m c (q+H i-H (j+1))) -
    (∑ i ∈ minus H 1 j, D m c (q+H (i+1)-H (j+1))) =
    L m c (q-H (j+1))-L m c q := by
  obtain ⟨h,v⟩ := mem_filter.mp hj
  obtain ⟨ha,hb⟩ := mem_Ico.mp h
  have u := (step j hb).resolve_left v
  have g := walk H n step 1 j ha hb.le
    (fun x => D m c (q+x-H (j+1))) (fun x => -L m c (q+x-H (j+1)-1))
    (by intro x; rw [diffD, show q+(x+1)-H (j+1)-1 = q+x-H (j+1) by omega]; ring)
  rw [root, show q+H j-H (j+1)-1=q by omega, show q+1-H (j+1)-1=q-H (j+1) by omega] at g
  linarith only [g]

theorem interchange (H : ℕ → ℤ) (n : ℕ) (F : ℕ → ℕ → ℤ) :
    (∑ i ∈ plus H 1 n, ∑ j ∈ minus H (i+1) n, F i j) =
    ∑ j ∈ minus H 1 n, ∑ i ∈ plus H 1 j, F i j := by
  calc
    _ = ∑ i ∈ plus H 1 n, ∑ j ∈ minus H 1 n, if i < j then F i j else 0 := by
      apply sum_congr rfl
      intro i _
      rw [← sum_filter]
      have r : (minus H 1 n).filter (fun j => i < j) = minus H (i+1) n := by
        ext j; by_cases t : isUp H j <;> simp [minus,t]; omega
      rw [r]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      have h := (mem_Ico.mp (mem_filter.mp hj).1).2
      rw [← sum_filter]
      have r : (plus H 1 n).filter (fun i => i < j) = plus H 1 j := by
        ext i; by_cases t : isUp H i <;> simp [plus,t]; omega
      rw [r]

def feeUp (H : ℕ → ℤ) (n : ℕ) (m c q : ℤ) :=
  ∑ i ∈ plus H 1 n, ∑ j ∈ plus H (i+1) n, D m c (q+H i-H j)
def feeDown (H : ℕ → ℤ) (n : ℕ) (m c q : ℤ) :=
  ∑ j ∈ minus H 1 n, ∑ i ∈ minus H 1 j, D m c (q+H (i+1)-H (j+1))

theorem pair_exchange (H : ℕ → ℤ) (n : ℕ) (step : path H n) (m c q : ℤ)
    (root : H 1 = 1) (last : H n = q) :
    feeUp H n m c q = feeDown H n m c q +
      (∑ i ∈ plus H 1 n, (L m c (H i)-L m c (q-1))) +
      (∑ j ∈ minus H 1 n, (L m c (q-H (j+1))-L m c q)) := by
  have a := sum_congr rfl (s₁ := plus H 1 n) (after_up H n step m c q last)
  have b := sum_congr rfl (s₁ := minus H 1 n) (before_down H n step m c q root)
  rw [sum_sub_distrib,interchange H n (fun i j => D m c (q+H i-H (j+1)))] at a
  rw [sum_sub_distrib] at b
  unfold feeUp feeDown
  linarith only [a,b]

def prim (f : ℤ → ℤ) (r : ℤ) :=
  (∑ i ∈ Ico (0:ℤ) r, f i) - ∑ i ∈ Ico r (0:ℤ), f i

def extra (m c q x : ℤ) := N m c x + N m c q + N m c (q-x) + L m c (q-x)
def primitive (m c q x : ℤ) :=
  prim (N m c) x + x*N m c q - prim (N m c) (q-x+1) - prim (L m c) (q-x+1)

theorem derivative (m c q x : ℤ) :
    primitive m c q (x+1) - primitive m c q x = extra m c q x := by
  unfold primitive extra prim
  rw [show q-(x+1)+1=q-x by omega]
  linarith only [signed_step (N m c) x,signed_step (N m c) (q-x),signed_step (L m c) (q-x)]

theorem ends (m c q : ℤ) :
    primitive m c q q - primitive m c q 1 = grouped m c q - price m c q := by
  unfold primitive grouped prim
  rw [show q-q+1=1 by omega,show q-1+1=q by omega]
  simp only [sum_add_distrib, ← mul_sum]
  have i : Ico (0:ℤ) 1 = {0} := by ext; simp; omega
  rw [i]
  simp only [Ico_eq_empty_of_le (by omega : (0:ℤ) ≤ 1), sum_empty, sum_singleton]
  ring

def column (H : ℕ → ℤ) (n : ℕ) (m c q : ℤ) := price m c q +
  (∑ i ∈ plus H 1 n, (N m c (H i)+L m c (H i)+N m c q+N m c (q-H i)+
    L m c (q-H i)-L m c (q-1))) - feeUp H n m c q

def downColumn (H : ℕ → ℤ) (n : ℕ) (m c q : ℤ) := grouped m c q +
  (∑ i ∈ minus H 1 n, (N m c (H (i+1))+N m c q+N m c (q-H (i+1))+L m c q)) -
    feeDown H n m c q

theorem exchange (H : ℕ → ℤ) (n : ℕ) (step : path H n) (hn : 1 ≤ n) (m c q : ℤ)
    (root : H 1 = 1) (last : H n = q) :
    column H n m c q = downColumn H n m c q := by
  have w := walk H n step 1 n hn le_rfl (extra m c q) (primitive m c q) (derivative m c q)
  rw [root,last,ends] at w
  have p := pair_exchange H n step m c q root last
  unfold column downColumn
  unfold extra at w
  simp only [sum_sub_distrib, sum_add_distrib] at p w ⊢
  linarith only [p,w]

end

end WangSorting.ColumnExchange
