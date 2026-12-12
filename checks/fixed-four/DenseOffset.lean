import ShiftedSites

/-! Upper radii d ≥ w. Write k = d-w+1 and m = n-2d-1.
Uniform bounds on the local charges of the height expansion. -/
namespace WangSorting.DenseOffset
open WangSorting.ShiftedSites
set_option maxHeartbeats 3000000

theorem eta_cap (m x : ℤ) (hm : 1 ≤ m) : eta m x ≤ 2*m := by
  unfold eta S
  split_ifs <;> omega

theorem eta_out (m x : ℤ) (hm : 1 ≤ m) (hx : 2 ≤ x) : eta m x = 0 := by
  unfold eta S
  split_ifs <;> omega

theorem K_out (m x : ℤ) (hm : 1 ≤ m) (hx : 2 ≤ x) : K m x = 0 := by
  unfold K U V
  split_ifs <;> omega

theorem K_pos (m x : ℤ) (hm : 1 ≤ m) (hx : 1 ≤ x) : K m x ≤ 2 := by
  unfold K U V
  split_ifs <;> omega

theorem K_low (m x : ℤ) (hx : x ≤ 0) : K m x ≤ 9-16*x := by
  unfold K U V
  split_ifs <;> omega

theorem K_pair (m x y : ℤ) (hm : 1 ≤ m) (h : 1-m ≤ x+y) :
    K m x + K m y ≤ 16*m := by
  unfold K U V
  split_ifs <;> omega

theorem three_small (m k a b c : ℤ) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (ha : a ≤ k) (hb : b ≤ k) (hc : c ≤ k) (e : a+b+c = k+1-m) :
    K m a + K m b + K m c - 16*m ≤ 2 := by
  by_cases u : 1 ≤ a
  · have := K_pos m a hm u
    have := K_pair m b c hm (by omega)
    omega
  by_cases v : 1 ≤ b
  · have := K_pos m b hm v
    have := K_pair m a c hm (by omega)
    omega
  by_cases t : 1 ≤ c
  · have := K_pos m c hm t
    have := K_pair m a b hm (by omega)
    omega
  have := K_low m a (by omega)
  have := K_low m b (by omega)
  have := K_low m c (by omega)
  omega

def raw (m k p q : ℤ) :=
  edge m (p+k) + edge m (q-p+k) + edge m (1-m-(q+k)) - (4+16*k)

def charge (m k p q : ℤ) :=
  if 0 < p then eta m (q-p+k) + eta m (q+k)
  else if p < q then eta m (p+k) + eta m (q+k)
  else raw m k p q

theorem charge_cap (m k p q : ℤ) (hm : 1 ≤ m) (hk : 1 ≤ k) (hq : 1-m-2*k ≤ q) :
    charge m k p q ≤ 4*m := by
  unfold charge
  split
  · linarith only [eta_cap m (q-p+k) hm, eta_cap m (q+k) hm]
  split
  · linarith only [eta_cap m (p+k) hm, eta_cap m (q+k) hm]
  have a := three_small m k (p+k) (q-p+k) (1-m-(q+k)) hm hk
    (by omega) (by omega) (by omega) (by omega)
  have b := triple m (-k) p q
  simp only [sub_neg_eq_add] at b
  unfold raw
  linarith only [a,b,hm]

theorem rising_zero (m k p q : ℤ) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hp : 0 < p) (h : p < q) : charge m k p q = 0 := by
  unfold charge
  rw [if_pos hp, eta_out m _ hm (by omega), eta_out m _ hm (by omega), add_zero]

theorem pos_exact (m k p q : ℤ) (hm : 1 ≤ m) (hk : 1 ≤ k) (hp : 0 < p) :
    raw m k p q -
      (∑ i ∈ Finset.range (p-1).toNat, missing4 m (q-p+k + (i:ℤ) + 1)) =
    charge m k p q := by
  have a := cancel_all_radii m (-k) p q (by omega)
  simp only [sub_neg_eq_add, K_out m (p+k) hm (by omega)] at a
  unfold raw charge
  rw [if_pos hp]
  linarith only [a]

theorem neg_exact (m k p q : ℤ) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hp : p ≤ 0) (h : p < q) :
    raw m k p q -
      (∑ i ∈ Finset.range (q-p-1).toNat, missing4 m (p+k + (i:ℤ) + 1)) =
    charge m k p q := by
  have a := all_radii_bracket m (-k) p q
  simp only [sub_neg_eq_add] at a
  rw [decomposition m (p+k)] at a
  have b := decomposition m (q-p+k)
  rw [K_out m (q-p+k) hm (by omega)] at b
  unfold raw charge
  rw [if_neg (by omega : ¬ 0 < p), if_pos h, successive_levels,
    show p+k+((q-p-1).toNat:ℤ) = q+k-1 by omega]
  linarith only [a,b]

def price (m k p : ℤ) :=
  E m (-k) (p+k) + E m (-k) (1-m-(p+k))

def goal (m k j : ℤ) := 4*(m*(j+k-1)-k-1)

theorem pos_price (m k p : ℤ) (hm : 1 ≤ m) (hk : 1 ≤ k) (hp : 1 ≤ p) :
    price m k p = goal m k p := by
  unfold price E goal
  split_ifs <;> omega

theorem low_half (m k x y : ℤ) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hx : x ≤ k) (hy : y ≤ 0) (e : x+y = 1-m) :
    E m (-k) x + E m (-k) y ≤ goal m k 1 := by
  have g : 4*m-8 ≤ goal m k 1 := by
    unfold goal
    linarith only [mul_nonneg (by omega : 0 ≤ m-1) (by omega : 0 ≤ k-1)]
  by_cases u : 2 ≤ x
  · have eq : E m (-k) y = 0 := if_pos (by omega)
    rw [eq, add_zero]
    unfold E goal
    rw [if_neg (by omega : ¬ x < 0), if_neg (by omega : x ≠ 0), if_neg (by omega : x ≠ 1)]
    linarith only [mul_le_mul_of_nonneg_left (by omega : x-1 ≤ k) (by omega : 0 ≤ m)]
  by_cases v : 2 ≤ m
  · unfold E
    split_ifs <;> omega
  unfold E
  split_ifs <;> omega

theorem low_price (m k p : ℤ) (hm : 1 ≤ m) (hk : 1 ≤ k) (hp : p ≤ 0)
    (hl : 1-m-2*k ≤ p) : price m k p ≤ goal m k 1 := by
  unfold price
  by_cases t : 1-m-(p+k) ≤ 0
  · exact low_half m k _ _ hm hk (by omega) t (by omega)
  rw [add_comm]
  exact low_half m k _ _ hm hk (by omega) (by omega) (by omega)

end WangSorting.DenseOffset
