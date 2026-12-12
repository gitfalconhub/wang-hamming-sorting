import WangSorting.CoreCertificatePacking

/-! Crossing identity for ordered pairs on a negative-drift cyclic walk.
Heights are the levels just before the steps. An arc has its initial
endpoint included and its final endpoint excluded. For two down-steps,
the same score is obtained by including only the final endpoint. -/
namespace WangSorting.CrossingCount
open Finset
set_option maxHeartbeats 1800000

def hit (h x : ℤ) : ℤ := if h ≤ x then 1 else 0
def ramp (h x : ℤ) := max (x-h) 0
def isUp (H : ℕ → ℤ) (i : ℕ) : Prop := H (i+1) = H i + 1
instance (H : ℕ → ℤ) (i : ℕ) : Decidable (isUp H i) := by unfold isUp; infer_instance
def path (H : ℕ → ℤ) (n : ℕ) := ∀ i < n, isUp H i ∨ H (i+1) = H i - 1
def arc (H : ℕ → ℤ) (n i j : ℕ) :=
  H j - H i + if j ≤ i then H n - H 0 else 0

theorem ramp_step (h x : ℤ) : ramp h (x+1)-ramp h x = hit h x := by
  unfold ramp hit
  split <;> omega

theorem split_walk (f g : ℕ → ℤ) (n t : ℕ) (ht : t ≤ n) :
    (∑ i ∈ range n, if i < t then f (i+1)-f i else g (i+1)-g i) =
      f t - f 0 + (g n - g t) := by
  rw [← sum_range_add_sum_Ico _ ht]
  have a : (∑ i ∈ range t, if i < t then f (i+1)-f i else g (i+1)-g i) =
      ∑ i ∈ range t, (f (i+1)-f i) :=
    sum_congr rfl (fun i hi => if_pos (mem_range.mp hi))
  have b : (∑ i ∈ Ico t n, if i < t then f (i+1)-f i else g (i+1)-g i) =
      ∑ i ∈ Ico t n, (g (i+1)-g i) :=
    sum_congr rfl (fun i hi => if_neg (not_lt.mpr (mem_Ico.mp hi).1))
  rw [a,b,sum_range_sub]
  have e := sum_range_add_sum_Ico (fun i => g (i+1)-g i) ht
  rw [sum_range_sub, sum_range_sub] at e
  omega

theorem forward_local (H : ℕ → ℤ) (n : ℕ) (step : path H n)
    (h B : ℤ) (j : ℕ) (hj : j < n) :
    (if isUp H j then hit h (H j+B+1) else -hit h (H j+B)) =
       ramp h (H (j+1)+B+1)-ramp h (H j+B+1) := by
  by_cases u : isUp H j
  · rw [if_pos u, show H (j+1)+B+1 = H j+B+1+1 by unfold isUp at u; omega, ramp_step]
  have d := (step j hj).resolve_left u
  rw [if_neg u, show H (j+1)+B+1 = H j+B by omega, ← ramp_step h (H j+B)]
  ring

theorem forward (H : ℕ → ℤ) (n : ℕ) (step : path H n) (h : ℤ)
    (hh : 0 ≤ h) (drift : H n-H 0 < 0) (i : ℕ) (hi : i < n) (hd : ¬ isUp H i) :
    (∑ j ∈ range n, if isUp H j then hit h (arc H n i j + 1)
       else -hit h (arc H n i j)) = 0 := by
  let f := fun j => ramp h (H j+(-H i+(H n-H 0))+1)
  let g := fun j => ramp h (H j+(-H i)+1)
  have e : (∑ j ∈ range n, if isUp H j then hit h (arc H n i j + 1)
       else -hit h (arc H n i j)) =
       ∑ j ∈ range n, if j < i+1 then f (j+1)-f j else g (j+1)-g j := by
    apply sum_congr rfl
    intro j hj
    by_cases a : j ≤ i
    · rw [if_pos (by omega : j < i+1), show arc H n i j = H j+(-H i+(H n-H 0)) by
        unfold arc; rw [if_pos a]; ring]
      exact forward_local H n step h _ j (mem_range.mp hj)
    rw [if_neg (by omega : ¬j < i+1), show arc H n i j = H j+(-H i) by
      unfold arc; rw [if_neg a]; ring]
    exact forward_local H n step h _ j (mem_range.mp hj)
  rw [e, split_walk f g n (i+1) hi]
  have d := (step i hi).resolve_left hd
  have c : f 0 = g n := by unfold f g; congr 1; ring
  rw [c]
  unfold f g ramp
  omega

theorem backward_local (H : ℕ → ℤ) (n : ℕ) (step : path H n)
    (h B : ℤ) (i : ℕ) (hi : i < n) :
    (if isUp H i then hit h (B-H i) else -hit h (B-H i+1)) =
       ramp (h-1) (B-H i)-ramp (h-1) (B-H (i+1)) := by
  have := step i hi
  unfold isUp hit ramp at *
  split_ifs <;> omega

theorem backward (H : ℕ → ℤ) (n : ℕ) (step : path H n) (h : ℤ)
    (hh : 0 ≤ h) (drift : H n-H 0 < 0) (j : ℕ) (hj : j < n) :
    (∑ i ∈ range n, if isUp H i then hit h (arc H n i j)
       else -hit h (arc H n i j+1)) = -(if h = 0 then 1 else 0 : ℤ) := by
  let f := fun i => -ramp (h-1) (H j-H i)
  let g := fun i => -ramp (h-1) (H j+(H n-H 0)-H i)
  have e : (∑ i ∈ range n, if isUp H i then hit h (arc H n i j)
       else -hit h (arc H n i j+1)) =
       ∑ i ∈ range n, if i < j then f (i+1)-f i else g (i+1)-g i := by
    apply sum_congr rfl
    intro i hi
    by_cases a : i < j
    · rw [if_pos a, show arc H n i j = H j-H i by unfold arc; rw [if_neg (by omega)]; ring,
        backward_local H n step h (H j) i (mem_range.mp hi)]
      unfold f; ring
    rw [if_neg a, show arc H n i j = H j+(H n-H 0)-H i by unfold arc; rw [if_pos (by omega)]; ring,
        backward_local H n step h (H j+(H n-H 0)) i (mem_range.mp hi)]
    unfold g; ring
  rw [e, split_walk f g n j hj.le]
  have c : g n = f 0 := by unfold f g; congr 2; ring
  rw [c]
  unfold f g ramp
  split <;> omega

def bothUp (H : ℕ → ℤ) (n : ℕ) (h : ℤ) (i j : ℕ) :=
  if isUp H i ∧ isUp H j then hit h (arc H n i j) else 0
def bothDown (H : ℕ → ℤ) (n : ℕ) (h : ℤ) (i j : ℕ) :=
  if ¬ isUp H i ∧ ¬ isUp H j then hit h (arc H n i j) else 0

theorem incidence (H : ℕ → ℤ) (n : ℕ) (step : path H n) (h : ℤ)
    (hh : 0 ≤ h) (drift : H n-H 0 < 0) :
    (∑ i ∈ range n, ∑ j ∈ range n, bothDown H n h i j) =
    (∑ i ∈ range n, ∑ j ∈ range n, bothUp H n h i j) +
    if h = 0 then (((range n).filter (isUp H)).card : ℤ) else (0:ℤ) := by
  let f := fun i j => if isUp H i then (0:ℤ) else
      if isUp H j then hit h (arc H n i j + 1) else -hit h (arc H n i j)
  let g := fun i j => if isUp H j then
      (if isUp H i then hit h (arc H n i j) else -hit h (arc H n i j+1)) else (0:ℤ)
  have e : ∀ i j, bothDown H n h i j - bothUp H n h i j = -(f i j + g i j) := by
    intro i j
    by_cases hi : isUp H i <;> by_cases hj : isUp H j <;>
      simp [bothDown,bothUp,f,g,hi,hj]
  have a : (∑ i ∈ range n, ∑ j ∈ range n, f i j) = 0 := by
    apply sum_eq_zero
    intro i hi
    by_cases u : isUp H i
    · simp [f,u]
    simp only [f,if_neg u]
    exact forward H n step h hh drift i (mem_range.mp hi) u
  have b : (∑ i ∈ range n, ∑ j ∈ range n, g i j) =
      ∑ j ∈ range n, if isUp H j then -(if h = 0 then 1 else 0 : ℤ) else 0 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    by_cases u : isUp H j
    · simp only [g,if_pos u]
      exact backward H n step h hh drift j (mem_range.mp hj)
    simp [g,u]
  rw [← sub_eq_iff_eq_add', ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib, e, sum_neg_distrib, sum_add_distrib]
  rw [a,b,← sum_filter, sum_const, nsmul_eq_mul]
  split <;> simp

def ups (H : ℕ → ℤ) (n : ℕ) := (range n).filter (isUp H)
def downs (H : ℕ → ℤ) (n : ℕ) := (range n).filter (fun i => ¬isUp H i)
def total (H : ℕ → ℤ) (n : ℕ) (h : ℤ) (I : Finset ℕ) :=
  ∑ i ∈ I, ∑ j ∈ I, hit h (arc H n i j)

theorem double_filter (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℕ → ℤ) (n : ℕ) :
    (∑ i ∈ (range n).filter P, ∑ j ∈ (range n).filter P, f i j) =
    ∑ i ∈ range n, ∑ j ∈ range n, if P i ∧ P j then f i j else 0 := by
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  rw [sum_filter]
  by_cases u : P i <;> simp [u]

theorem directed_count (H : ℕ → ℤ) (n : ℕ) (step : path H n) (h : ℤ)
    (hh : 0 ≤ h) (drift : H n-H 0 < 0) :
    total H n h (downs H n) = total H n h (ups H n) +
      if h = 0 then ((ups H n).card : ℤ) else 0 := by
  unfold total ups downs
  rw [double_filter, double_filter]
  exact incidence H n step h hh drift

theorem drift_count (H : ℕ → ℤ) (n : ℕ) (step : path H n) :
    H n - H 0 = ((ups H n).card:ℤ) - (downs H n).card := by
  have e : H n-H 0 =
      ∑ i ∈ range n, ((if isUp H i then (1:ℤ) else 0) - (if ¬isUp H i then (1:ℤ) else 0)) := by
    rw [← sum_range_sub H]
    apply sum_congr rfl
    intro i hi
    have := step i (mem_range.mp hi)
    unfold isUp at *
    split_ifs <;> omega
  rw [e, sum_sub_distrib, ← sum_filter, ← sum_filter]
  simp [ups,downs]

end WangSorting.CrossingCount
