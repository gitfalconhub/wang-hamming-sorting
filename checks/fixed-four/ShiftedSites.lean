import PairChord
/-! Uniform shift x = v-c, c=w-1-d. Separate the pair part independent
of the two interior minority counts from the parts assigned to triples. -/
namespace WangSorting.ShiftedSites
open WangSorting.PairChord
set_option maxHeartbeats 1600000

def E (m c x : ℤ) : ℤ :=
  if x < 0 then 0 else if x = 0 then c-1 else if x = 1 then m-3+3*c
  else 4*(m*(x-1)+c-1)
def U (x : ℤ) : ℤ :=
  if x ≤ -2 then 0 else if x = -1 then 1 else if x = 0 then 5
  else if x = 1 then 14 else 16*x-4
def V (x : ℤ) : ℤ :=
  if x < 0 then 0 else if x = 0 then -2 else if x = 1 then -9
  else if x = 2 then -21 else -16*x+12

theorem split_pair (r s m c x : ℤ) :
    P (r+s+1-c) m r s x = E m c x + s * U x + r * V x := by
  unfold P line E U V
  by_cases h : x ≤ -2
  · simp [h, show x < 0 by omega]
  by_cases y : 3 ≤ x
  · rw [if_neg h, if_neg (by omega : x ≠ -1), if_neg (by omega : x ≠ 0),
        if_neg (by omega : x ≠ 1), if_neg (by omega : x ≠ 2)]
    simp only [if_neg h, if_neg (by omega : ¬ x < 0), if_neg (by omega : x ≠ -1),
      if_neg (by omega : x ≠ 0), if_neg (by omega : x ≠ 1), if_neg (by omega : x ≠ 2)]
    ring
  have a : -1 ≤ x := by omega
  have b : x ≤ 2 := by omega
  interval_cases x <;> norm_num <;> ring

def K (m x : ℤ) := U x + V (1-m-x) - 16*x + 4
def edge (m x : ℤ) := U x + V (1-m-x)

theorem triple (m c p q : ℤ) :
    edge m (p-c) + edge m (q-p-c) + edge m (1-m-(q-c)) =
    4 - 16*c + K m (p-c) + K m (q-p-c) + K m (1-m-(q-c)) - 16*m := by
  unfold edge K
  ring


-- A finite version of the bracket identity. T is the tail sum of the
-- fourth-grade deficits and eta is the residual after that tail is removed.
theorem bracket (m c p q : ℤ) (T etaM : ℤ → ℤ) (hK : ∀ x, K m x = etaM x + T x)
    (hT : ∀ x, T (1-m-x) = 16*m-T (x-1))
    (hE : ∀ x, etaM (1-m-x) = etaM x) :
    edge m (p-c) + edge m (q-p-c) + edge m (1-m-(q-c)) =
    4 - 16*c + K m (p-c) + etaM (q-p-c) + etaM (q-c) +
    T (q-p-c) - T (q-c-1) := by
  rw [triple, hK (q-p-c), hK (1-m-(q-c)), hE, hT]
  ring

def R (x : ℤ) : ℤ :=
  if x ≤ -2 then -16*x else if x = -1 then 17 else if x = 0 then 6
  else if x = 1 then 1 else 0
def S (x : ℤ) : ℤ :=
  if x < 0 then 4 else if x = 0 then 3 else if x = 1 then 1 else 0
def T (m x : ℤ) := R x - R (x+m)
def eta (m x : ℤ) := S x - S (x+m)

theorem left (x : ℤ) : U x - 16*x + 4 = R x + S x := by
  unfold U R S
  split_ifs <;> omega

theorem right (x : ℤ) : V (1-x) = -(R x + S x) := by
  unfold V R S
  split_ifs <;> omega

theorem decomposition (m x : ℤ) : K m x = eta m x + T m x := by
  unfold K eta T
  rw [show 1-m-x = 1-(x+m) by omega, right]
  linarith only [left x]

theorem Rmirror (x : ℤ) : R (-x) = 16*x + R x := by
  unfold R
  split_ifs <;> omega

theorem Smirror (x : ℤ) : S (1-x) = 4 - S x := by
  unfold S
  split_ifs <;> omega

theorem complement_tail (m x : ℤ) : T m (1-m-x) = 16*m-T m (x-1) := by
  unfold T
  rw [show 1-m-x+m = -(x-1) by omega, show 1-m-x = -(x-1+m) by omega,
    Rmirror, Rmirror]
  ring

theorem complement_eta (m x : ℤ) : eta m (1-m-x) = eta m x := by
  unfold eta
  rw [show 1-m-x+m = 1-x by omega, show 1-m-x = 1-(x+m) by omega, Smirror, Smirror]
  ring

theorem Rstep (x : ℤ) : R (x-1) - R x = 16-bin4 (x+1) := by
  unfold R bin4
  split_ifs <;> omega

theorem Bmirror (x : ℤ) : bin4 (3-x) = 16-bin4 x := by
  unfold bin4
  split_ifs <;> omega

theorem four_step (m x : ℤ) :
    T m (x-1) - T m x = 16 - (bin4 (x+1) + bin4 ((1-m-x)+1)) := by
  unfold T
  rw [show x-1+m = x+m-1 by omega, show 1-m-x+1 = 3-(x+m+1) by omega, Bmirror]
  linarith only [Rstep x, Rstep (x+m)]

theorem all_radii_bracket (m c p q : ℤ) :
    edge m (p-c) + edge m (q-p-c) + edge m (1-m-(q-c)) =
    4 - 16*c + K m (p-c) + eta m (q-p-c) + eta m (q-c) +
    T m (q-p-c) - T m (q-c-1) :=
  bracket m c p q (T m) (eta m) (decomposition m) (complement_tail m) (complement_eta m)

-- Tail word begins at a and ends at b. k is the number of its linear
-- changes. u is the available distance budget after paying for the tail.
def stepBit (a b : Bool) : ℤ := if a = b then 0 else 1
def hit (k u : ℤ) : ℤ := if k ≤ 4 ∧ 0 ≤ u then 1 else 0
def addBits (a b x y : Bool) (k u : ℤ) : ℤ :=
  hit (k + stepBit b x + stepBit x y + stepBit y a)
    (u - stepBit false x - stepBit true y)
def pay (u : ℤ) : ℤ := if 0 ≤ u then 1 else 0

theorem delete01 (a b : Bool) (k u : ℤ) (hk : 0 ≤ k)
    (parity : (k = 0 ∨ k = 2 ∨ k = 4 → a = b) ∧ (k = 1 ∨ k = 3 → a ≠ b)) :
    addBits a b false false k u + addBits a b false true k u +
      addBits a b true false k u + addBits a b true true k u - hit k (u-1) =
    (if k ≤ 2 then pay u + pay (u-1) + pay (u-2)
     else if k = 3 then (if a then pay u + pay (u-1) else pay (u-1) + pay (u-2))
     else 0) := by
  cases a <;> cases b <;> simp [addBits, hit, stepBit, pay] at * <;>
    split_ifs <;> omega

def missing4 (m x : ℤ) := 16 - (bin4 (x+1) + bin4 ((1-m-x)+1))

theorem successive_levels (m x : ℤ) (n : ℕ) :
    ∑ i ∈ Finset.range n, missing4 m (x + (i:ℤ) + 1) = T m x - T m (x + (n:ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    unfold missing4
    rw [← four_step, show x+(n:ℤ)+1-1 = x+(n:ℤ) by omega, Nat.cast_succ,
      ← add_assoc x (n:ℤ) 1]
    ring

theorem cancel_all_radii (m c p q : ℤ) (hp : 1 ≤ p) :
    edge m (p-c) + edge m (q-p-c) + edge m (1-m-(q-c)) -
      (∑ i ∈ Finset.range (p-1).toNat, missing4 m (q-p-c + (i:ℤ) + 1)) =
    4 - 16*c + K m (p-c) + eta m (q-p-c) + eta m (q-c) := by
  rw [all_radii_bracket, successive_levels, show q-p-c + ((p-1).toNat:ℤ) = q-c-1 by omega]
  ring

theorem nonpositive_start (m c p q : ℤ) (hp : p ≤ 0) :
    edge m (p-c) + edge m (q-p-c) + edge m (1-m-(q-c)) =
    4 - 16*c + K m (p-c) + eta m (q-p-c) + eta m (q-c) -
      (∑ i ∈ Finset.range (1-p).toNat, missing4 m (q-c-1 + (i:ℤ) + 1)) := by
  rw [all_radii_bracket, successive_levels, show q-c-1+((1-p).toNat:ℤ) = q-p-c by omega]
  ring

theorem nonpositive_bound (m c p q : ℤ) (hp : p ≤ 0) (hm : 0 ≤ m) :
    edge m (p-c) + edge m (q-p-c) + edge m (1-m-(q-c)) ≤
    4 - 16*c + K m (p-c) + eta m (q-p-c) + eta m (q-c) := by
  rw [nonpositive_start _ _ _ _ hp]
  apply sub_le_self
  apply Finset.sum_nonneg
  intro i _
  unfold missing4
  exact sub_nonneg.mpr (four_cap _ _ (by omega))

end WangSorting.ShiftedSites
