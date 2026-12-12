import LowerTelescope
/-! Exact bounds for the exceptional lower offsets in cutoff-four-proof.md.
N and L use m=Q+2c+1. P includes the reverse orientation at (c,Q,q)=(0,0,0). -/
namespace WangSorting.TransitionCosts
open WangSorting.ShiftedSites WangSorting.LowerTelescope
set_option maxHeartbeats 2600000

def price (m c r : ℤ) := E₀ m c r + E₀ m c (2*c+1-m-r)
def rate (m c r : ℤ) :=
  price m c (r+1)-price m c r + 2*N m c r + r*N m c (r+1)-(r-1)*N m c r
def cost (m c q y : ℤ) := N m c y + N m c q + N m c (q-y)

theorem N_pos (m c x : ℤ) (hx : 1 ≤ x) (hc : c ≤ 1) :
    N m c x ≤ 3 := by
  unfold N eta S
  split_ifs <;> omega

theorem N_pos_zero (m x : ℤ) (hx : 1 ≤ x) : N m 0 x ≤ 1 := by
  unfold N eta S
  split_ifs <;> omega

theorem cost_one (m q y : ℤ) (hq : 1 ≤ q) : cost m 1 q y ≤ 10 := by
  unfold cost
  have a := N_pos m 1 q hq le_rfl
  by_cases h : 1 ≤ y
  · linarith only [a, N_pos m 1 y h le_rfl, cap m 1 (q-y)]
  linarith only [a, N_pos m 1 (q-y) (by omega) le_rfl, cap m 1 y]

theorem cost_zero (m q y : ℤ) (hq : 1 ≤ q) : cost m 0 q y ≤ 6 := by
  unfold cost
  have a := N_pos_zero m q hq
  by_cases h : 1 ≤ y
  · linarith only [a, N_pos_zero m y h, cap m 0 (q-y)]
  linarith only [a, N_pos_zero m (q-y) (by omega), cap m 0 y]

theorem cost_balanced (q y : ℤ) (hq : 1 ≤ q) : cost 1 0 q y ≤ 4 := by
  unfold cost
  have a := N_pos_zero 1 q hq
  by_cases h : 1 ≤ y
  · linarith only [a,N_pos_zero 1 y h,eta_cap' (q-y)]
  linarith only [a,N_pos_zero 1 (q-y) (by omega),eta_cap' y]
where
  eta_cap' (x : ℤ) : N 1 0 x ≤ 2 := by unfold N eta S; split_ifs <;> omega

theorem zero_cost (m y : ℤ) (hm : 1 ≤ m) :
    cost m 0 0 y ≤
      if m = 1 then (if y = 0 then 6 else 4)
      else if m = 2 then (if y = 0 then 9 else 7) else 9 := by
  have a : N m 0 0 = if m=1 then 2 else 3 := by
    unfold N eta S; split_ifs <;> omega
  have b : ∀ u, 0 < u → N m 0 u + N m 0 (-u) ≤
      (if m = 1 then 2 else if m = 2 then 4 else 6) := by
    intro u hu
    by_cases e : u = 1
    · subst u
      have h : N m 0 1 = 1 := by unfold N eta S; split_ifs <;> omega
      rw [h]
      unfold N eta S; split_ifs <;> omega
    have h : N m 0 u = 0 := by unfold N eta S; split_ifs <;> omega
    rw [h]
    by_cases t : m=1
    · rw [if_pos t]
      subst m; unfold N eta S; split_ifs <;> omega
    have := cap m 0 (-u)
    split_ifs <;> omega
  unfold cost
  rw [zero_sub]
  by_cases t : y = 0
  · subst y; rw [neg_zero]; split_ifs at a ⊢ <;> omega
  by_cases e : 0 < y
  · have h := b y e
    split_ifs at h a ⊢ <;> omega
  have h := b (-y) (by omega)
  rw [neg_neg] at h
  split_ifs at h a ⊢ <;> omega

theorem one_cost (m y : ℤ) (hm : 3 ≤ m) :
    cost m 1 0 y ≤
      if m = 3 then (if y = 0 then 12 else 10)
      else if m = 4 then (if y = 0 then 12 else 11) else 12 := by
  have a : N m 1 0 = 4 := by unfold N eta S; split_ifs <;> omega
  have b : ∀ u, 0 < u → N m 1 u + N m 1 (-u) ≤
      (if m = 3 then 6 else 7) := by
    intro u hu
    by_cases e : u = 1
    · subst u
      have h : N m 1 1 = 3 := by unfold N eta S; split_ifs <;> omega
      rw [h]
      unfold N eta S; split_ifs <;> omega
    have h : N m 1 u ≤ 1 := by unfold N eta S; split_ifs <;> omega
    have := cap m 1 (-u)
    split_ifs <;> omega
  unfold cost
  rw [a,zero_sub]
  by_cases t : y = 0
  · subst y; rw [neg_zero,a]; split_ifs <;> omega
  by_cases e : 0 < y
  · have h := b y e
    split_ifs at h ⊢ <;> omega
  have h := b (-y) (by omega)
  rw [neg_neg] at h
  split_ifs at h ⊢ <;> omega

theorem reverse_empty (m c r : ℤ) (h : c+1-m-r < 0) :
    price m c r = E₀ m c r := by
  unfold price
  have e : E₀ m c (2*c+1-m-r) = 0 := if_pos (by omega)
  rw [e, add_zero]

theorem rate_low (m c r : ℤ) (hr : r ≤ c-2) (hu : 2 ≤ r-c+m) :
    rate m c r = 12 := by
  unfold rate
  rw [reverse_empty m c r (by omega), reverse_empty m c (r+1) (by omega),
    lowN _ _ _ hu, lowN m c (r+1) (by omega),
    show S (r-c) = 4 from if_pos (by omega),
    show S (r+1-c) = 4 from if_pos (by omega),
    show E₀ m c r = 0 from if_pos (by omega), show E₀ m c (r+1) = 0 from if_pos (by omega)]
  omega

theorem rate_high (m c r : ℤ) (hm : 1 ≤ m) (h : c+2 ≤ r) :
    rate m c r = 4*m := by
  have n : ∀ i, c+2 ≤ i → N m c i = 0 := by
    intro i hi
    rw [lowN _ _ _ (by omega)]
    unfold S; split_ifs <;> omega
  have p : ∀ i, c+2 ≤ i → price m c i = 4*(m*(i-c-1)+c-1) := by
    intro i hi
    rw [reverse_empty _ _ _ (by omega)]
    unfold E₀ E; split_ifs <;> omega
  unfold rate
  rw [p _ h, p _ (by omega), n _ h, n _ (by omega)]
  ring

theorem rate_one (m r : ℤ) (hm : 3 ≤ m) (hr : 3-m ≤ r) :
    rate m 1 r = if r ≤ 0 then 12 else if r = 1 then m+7 else
      if r = 2 then 3*m+1 else 4*m := by
  by_cases a : r ≤ -1
  · rw [rate_low _ _ _ (by omega) (by omega),if_pos (by omega)]
  by_cases b : 3 ≤ r
  · rw [rate_high _ _ _ (by omega) b]
    split_ifs <;> omega
  have e : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases e with f|f|f <;> subst r <;> unfold rate <;>
    rw [reverse_empty _ _ _ (by omega), reverse_empty _ _ _ (by omega),
      lowN _ _ _ (by omega), lowN _ _ _ (by omega)] <;>
    norm_num [S,E₀,E] <;> ring

theorem rate_zero (m r : ℤ) (hm : 1 ≤ m) (hr : 0 ≤ r) :
    rate m 0 r = if r = 0 then (if m = 1 then 6 else m+7) else
      if r = 1 then 3*m+1 else 4*m := by
  by_cases a : 2 ≤ r
  · rw [rate_high _ _ _ hm a]
    split_ifs <;> omega
  by_cases b : r = 1
  · subst r
    unfold rate
    rw [reverse_empty _ _ _ (by omega), reverse_empty _ _ _ (by omega),
      lowN _ _ _ (by omega), lowN _ _ _ (by omega)]
    norm_num [S,E₀,E]
    ring
  have e : r = 0 := by omega
  subst r
  by_cases f : m = 1
  · subst m; norm_num [rate,price,E₀,E,N,eta,S]
  unfold rate
  rw [reverse_empty _ _ _ (by omega), reverse_empty _ _ _ (by omega),
    lowN _ _ _ (by omega), lowN _ _ _ (by omega)]
  rw [if_pos (by omega : (0:ℤ) = 0),if_neg f]
  norm_num [S,E₀,E]
  ring

theorem equal_reserve (a z : ℤ) (hz : 0 ≤ z) :
    (6*z+4*(a-z)-2*(z*(z-1)/2) ≤ 4*a+2) ∧
    (2 ≤ a → 9*z+7*(a-z)-5*(z*(z-1)/2) ≤ 8*a) ∧
    (12*z+10*(a-z)-3*(z*(z-1)/2) ≤ 10*a+2) ∧
    (12*z+11*(a-z)-4*(z*(z-1)/2) ≤ 11*a+1) := by
  have e : 2*(z-1) ≤ z*(z-1) := by
    by_cases h : 2 ≤ z
    · exact mul_le_mul_of_nonneg_right h (by omega)
    have l : z = 0 ∨ z = 1 := by omega
    rcases l with h|h <;> subst z <;> norm_num
  have u : 0 ≤ z*(z-1) := by
    by_cases h : z = 0
    · simp [h]
    exact mul_nonneg hz (by omega)
  omega

end WangSorting.TransitionCosts
