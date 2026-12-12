import ShiftedSites
import SparseSign

/-! Lower radii c = w-1-d ≥ 2. The analytic step after the
positive/negative crossing identity and the ordered-pair estimate. -/
namespace WangSorting.LowerTelescope
open WangSorting.ShiftedSites Finset
set_option maxHeartbeats 1800000

def N (m c x : ℤ) := eta m (x-c)
def L (m c x : ℤ) := T m (x-c)
def D (m c x : ℤ) := missing4 m (x-c)
def E₀ (m c x : ℤ) := E m c (x-c)

theorem cap (m c x : ℤ) : N m c x ≤ 4 := by
  unfold N eta S
  split_ifs <;> omega

theorem lowN (m c x : ℤ) (h : 2 ≤ x-c+m) :
    N m c x = S (x-c) := by
  unfold N eta
  have e : S (x-c+m) = 0 := by unfold S; split_ifs <;> omega
  rw [e, sub_zero]

def slope (m c r : ℤ) :=
  E₀ m c (r+1) - E₀ m c r + 2*N m c r + r*N m c (r+1) - (r-1)*N m c r

theorem slope_lower (m c r : ℤ) (hc : 2 ≤ c) (hm : 2*c+1 ≤ m) (hr : 2 ≤ r-c+m) :
    12 ≤ slope m c r := by
  unfold slope
  rw [lowN m c r hr, lowN m c (r+1) (by omega)]
  by_cases a : r ≤ c-2
  · have u : S (r-c) = 4 := if_pos (by omega)
    have v : S (r+1-c) = 4 := if_pos (by omega)
    have w : E₀ m c (r+1) = 0 := if_pos (by omega)
    have z : E₀ m c r = 0 := if_pos (by omega)
    rw [u,v,w,z]
    omega
  by_cases b : c+2 ≤ r
  · have u : S (r-c) = 0 := by unfold S; split_ifs <;> omega
    have v : S (r+1-c) = 0 := by unfold S; split_ifs <;> omega
    rw [u,v,mul_zero,mul_zero,mul_zero]
    unfold E₀ E
    split_ifs <;> first | omega | linarith only [hm,hc]
  have f : r = c-1 ∨ r = c ∨ r = c+1 := by omega
  rcases f with e|e|e <;> subst r <;>
    simp only [show c-1-c = -1 by omega, show c-1+1-c = 0 by omega,
      show c+1-c = 1 by omega, show c+1+1-c = 2 by omega, sub_self, E₀] <;>
    norm_num [S,E] <;> linarith

def rankCost (m c q : ℤ) (a : ℕ) :=
  ∑ j ∈ range a, ∑ i ∈ range j, D m c (q+(i:ℤ)+1)

theorem one_rank (m c q : ℤ) (j : ℕ) :
    ∑ i ∈ range j, D m c (q+(i:ℤ)+1) = L m c q - L m c (q+(j:ℤ)) := by
  unfold L D
  rw [show q+(j:ℤ)-c = q-c+(j:ℤ) by omega, ← successive_levels]
  apply sum_congr rfl
  intro i _
  congr 1
  omega

theorem weighted_sum (m c q : ℤ) (a : ℕ) :
    (a:ℤ)*(12+L m c q)-rankCost m c q a =
    ∑ i ∈ range a, (12+L m c (q+(i:ℤ))) := by
  unfold rankCost
  simp_rw [one_rank]
  rw [sum_sub_distrib, sum_add_distrib, sum_const, sum_const,
    card_range, nsmul_eq_mul, nsmul_eq_mul]
  ring

theorem rise_sum (m c q : ℤ) (a : ℕ) (hc : 2 ≤ c) (hm : 2*c+1 ≤ m) (hq : 2 ≤ q-c+m)
    (X : ℤ → ℤ) (step : ∀ r, q ≤ r → X (r+1)-X r = slope m c r + L m c r) :
    X q + ∑ i ∈ range a, (12+L m c (q+(i:ℤ))) ≤ X (q+(a:ℤ)) := by
  induction a with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ, ← add_assoc q (n:ℤ) 1]
    have g := step (q+n) (by omega)
    have h := slope_lower m c (q+n) hc hm (by omega)
    linarith only [g,h,ih]

def pairCost (m c q : ℤ) (Y : ℕ → ℤ) (a : ℕ) :=
  ∑ j ∈ range a, ∑ i ∈ range j, D m c (q+Y i-Y j)
def fromNegative (m c q : ℤ) (Y : ℕ → ℤ) (a : ℕ) (X : ℤ → ℤ) :=
  X q + (∑ i ∈ range a, (N m c (Y i)+N m c q+N m c (q-Y i)+L m c q)) -
    pairCost m c q Y a

theorem lower_column (m c q : ℤ) (a : ℕ) (hc : 2 ≤ c) (hm : 2*c+1 ≤ m)
    (hq : 2 ≤ q-c+m) (X : ℤ → ℤ) (Y : ℕ → ℤ)
    (step : ∀ r, q ≤ r → X (r+1)-X r = slope m c r + L m c r)
    (pairs : rankCost m c q a ≤ pairCost m c q Y a) :
    fromNegative m c q Y a X ≤ X (q+(a:ℤ)) := by
  have bound : (∑ i ∈ range a, (N m c (Y i)+N m c q+N m c (q-Y i)+L m c q)) ≤
      ∑ _i ∈ range a, (12+L m c q) := by
    apply sum_le_sum
    intro i _
    linarith only [cap m c (Y i), cap m c q, cap m c (q-Y i)]
  rw [sum_const, card_range, nsmul_eq_mul] at bound
  have h := rise_sum m c q a hc hm hq X step
  rw [← weighted_sum] at h
  unfold fromNegative
  linarith only [bound,h,pairs]

theorem sorted_term (m c q l u : ℤ) (hm : 2*c+1 ≤ m) (hc : 0 ≤ c)
    (lo : -l ≤ q+u) (hi : q+u ≤ q+l) (hq : 0 ≤ q) :
    D m c (q+l) ≤ D m c (q+u) := by
  have b := WangSorting.SparseSign.matched_four c (m-c+1) 1 (q+u) (q+l)
    (by omega) (max_le_iff.mpr ⟨hi,by omega⟩)
  unfold WangSorting.SparseSign.top at b
  unfold D missing4
  rw [show q+l-c+1 = 1-c+(q+l) by omega,
    show 1-m-(q+l-c)+1 = 1-c+(c+2-(m-c+1)-(q+l)) by omega,
    show q+u-c+1 = 1-c+(q+u) by omega,
    show 1-m-(q+u-c)+1 = 1-c+(c+2-(m-c+1)-(q+u)) by omega]
  exact sub_le_sub_left b _

end WangSorting.LowerTelescope
