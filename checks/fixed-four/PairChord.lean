import WangSorting.CoreCertificatePacking

/-! Cutoff four. A folded two- and three-site coefficient and its grouped chord.
The connection from the circular-word count to these coefficients is a separate written proof. -/
namespace WangSorting.PairChord
set_option maxHeartbeats 3000000

theorem interpolate (f : ℤ → ℤ) (a b x k : ℤ)
    (ha : a ≤ x) (hb : x ≤ b) (hk : 0 ≤ k)
    (h : (b-a)*f x = (b-x)*f a + (x-a)*f b + k*(x-a)*(b-x)*(b-a))
    (h₁ : 0 ≤ f a) (h₂ : 0 ≤ f b) : 0 ≤ f x := by
  by_cases e : a = b
  · rwa [show x = a by omega]
  have hp : 0 < b-a := by omega
  apply le_of_mul_le_mul_left _ hp
  rw [mul_zero, h]
  exact add_nonneg (add_nonneg (mul_nonneg (by omega) h₁) (mul_nonneg (by omega) h₂))
    (mul_nonneg (mul_nonneg (mul_nonneg hk (by omega)) (by omega)) hp.le)

def G0 (W Z t m : ℤ) := 4*((-(Z+W+1-m)-2*m+4*(W-t))*Z +
    m*(Z+1-m-t)*(Z+5*t)) - 2*(3*W+2*t)*Z
def G1 (W Z t m : ℤ) := 4*m*(Z-1-m-t)*(Z+5*t) -
    Z*((Z+W+1-m)+2*m+W+t-5*(W-t))

theorem G0_nonneg (W Z t m : ℤ) (hw : 1 ≤ W) (hz : 5*W+2 ≤ Z)
    (hl : -W ≤ t) (hr : t ≤ W) (hm : 2 ≤ m) (hu : m ≤ Z-W-3) :
    0 ≤ G0 W Z t m := by
  let x := W-1
  let y := Z-5*W-2
  have hx : 0 ≤ x := by unfold x; omega
  have hy : 0 ≤ y := by unfold y; omega
  have ew : W = x+1 := by unfold x; omega
  have ez : Z = 5*W+2+y := by unfold y; omega
  apply interpolate (fun u => G0 W Z u m) (-W) W t (20*m) hl hr (by omega)
    (by unfold G0; ring)
  · apply interpolate (G0 W Z (-W)) 2 (Z-W-3) m (4*(Z+5*(-W))) hm hu (by omega)
      (by unfold G0; ring)
    · rw [show G0 W Z (-W) 2 = 14 + 30*y + 4*y^2 + 68*x + 34*x*y + 30*x^2 by unfold G0; rw [ez,ew]; ring]
      positivity
    · rw [show G0 W Z (-W) (Z-W-3) = 18 + 46*y + 16*y^2 + 80*x + 86*x*y + 8*x*y^2 + 14*x^2 + 32*x^2*y by unfold G0; rw [ez,ew]; ring]
      positivity
  · apply interpolate (G0 W Z W) 2 (Z-W-3) m (4*(Z+5*W)) hm hu (by omega)
      (by unfold G0; ring)
    · rw [show G0 W Z W 2 = 102 + 54*y + 4*y^2 + 276*x + 58*x*y + 150*x^2 by unfold G0; rw [ez,ew]; ring]
      positivity
    · rw [show G0 W Z W (Z-W-3) = 170 + 126*y + 8*y^2 + 608*x + 134*x*y + 390*x^2 by unfold G0; rw [ez,ew]; ring]
      positivity

theorem G1_nonneg (W Z t m : ℤ) (hw : 1 ≤ W) (hz : 5*W+2 ≤ Z)
    (hl : -W ≤ t) (hr : t ≤ W) (hm : 1 ≤ m) (hu : m ≤ Z-W-3) :
    0 ≤ G1 W Z t m := by
  let x := W-1
  let y := Z-5*W-2
  have hx : 0 ≤ x := by unfold x; omega
  have hy : 0 ≤ y := by unfold y; omega
  have ew : W = x+1 := by unfold x; omega
  have ez : Z = 5*W+2+y := by unfold y; omega
  apply interpolate (fun u => G1 W Z u m) (-W) W t (20*m) hl hr (by omega)
    (by unfold G1; ring)
  · apply interpolate (G1 W Z (-W)) 1 (Z-W-3) m (4*(Z+5*(-W))) hm hu (by omega)
      (by unfold G1; ring)
    · rw [show G1 W Z (-W) 1 = 48 + 25*y + 3*y^2 + 76*x + 23*x*y + 20*x^2 by unfold G1; rw [ez,ew]; ring]
      positivity
    · rw [show G1 W Z (-W) (Z-W-3) = 82 + 64*y + 14*y^2 + 166*x + 94*x*y + 8*x*y^2 + 64*x^2 + 32*x^2*y by unfold G1; rw [ez,ew]; ring]
      positivity
  · apply interpolate (G1 W Z W) 1 (Z-W-3) m (4*(Z+5*W)) hm hu (by omega)
      (by unfold G1; ring)
    · rw [show G1 W Z W 1 = 108 + 45*y + 3*y^2 + 236*x + 43*x*y + 120*x^2 by unfold G1; rw [ez,ew]; ring]
      positivity
    · rw [show G1 W Z W (Z-W-3) = 190 + 92*y + 6*y^2 + 470*x + 90*x*y + 260*x^2 by unfold G1; rw [ez,ew]; ring]
      positivity

def line (d m r s x : ℤ) := 4*((m+4*(s-r))*x-d-m+4*r)
def P (d m r s x : ℤ) :=
  if x ≤ -2 then 0 else if x = -1 then s else if x = 0 then -d+6*s-r
  else if x = 1 then m-3*d+17*s-6*r else line d m r s x - (if x = 2 then r else 0)
def C (Z d m r s x : ℤ) := Z*line d m r s x + 4*m*(d-s-x)*(Z+5*(s-r))

theorem reflectC (Z d m r s x : ℤ) (e : Z = 2*d+m-1-(r+s)) :
    C Z d m r s x = C Z d m s r (1-m-x) := by
  rw [e]
  unfold C line
  ring

theorem side (Z d m r s x : ℤ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hw : 1 ≤ r+s)
    (hd : r+s+2 ≤ d) (hz : 5*(r+s)+2 ≤ Z) (hm : 1 ≤ m)
    (e : Z = 2*d+m-1-(r+s)) (hx : 1 ≤ x) (hu : x ≤ d-s) :
    Z*(P d m r s x + P d m s r (1-m-x)) ≤ C Z d m r s x := by
  have zp : 0 ≤ Z := by omega
  by_cases ex : x = 1
  · subst x
    have a := G1_nonneg (r+s) Z (s-r) m hw hz (by omega) (by omega) hm (by omega)
    have b : P d m s r (1-m-1) ≤ r := by
      unfold P
      split_ifs <;> omega
    have c : P d m r s 1 = m-3*d+17*s-6*r := by unfold P; norm_num
    have f := mul_le_mul_of_nonneg_left b zp
    rw [c]
    unfold G1 at a
    unfold C line
    rw [e] at a f ⊢
    linarith only [a,f]
  · have a : P d m r s x ≤ line d m r s x := by
      unfold P
      split_ifs <;> omega
    have b : P d m s r (1-m-x) = 0 := if_pos (by omega)
    rw [b, add_zero]
    exact (mul_le_mul_of_nonneg_left a zp).trans
      (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)))

theorem atZero (Z d m r s : ℤ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hw : 1 ≤ r+s)
    (hd : r+s+2 ≤ d) (hz : 5*(r+s)+2 ≤ Z) (hm : 2 ≤ m)
    (e : Z = 2*d+m-1-(r+s)) : Z*(r+5*s) ≤ C Z d m r s 0 := by
  have a := G0_nonneg (r+s) Z (s-r) m hw hz (by omega) (by omega) hm (by omega)
  unfold G0 at a
  unfold C line
  rw [e] at a ⊢
  linarith only [a]

theorem slope (Z d m r s x : ℤ) (hx : x ≤ 0) (hl : 16*(s-r)*Z-20*m*(s-r) ≤ 0) :
    C Z d m r s 0 ≤ C Z d m r s x := by
  unfold C line
  linarith only [mul_nonneg_of_nonpos_of_nonpos hx hl]

theorem central (Z d m r s x : ℤ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hw : 1 ≤ r+s)
    (hd : r+s+2 ≤ d) (hz : 5*(r+s)+2 ≤ Z) (hm : 1 ≤ m)
    (e : Z = 2*d+m-1-(r+s)) (hx : x ≤ 0) (hu : 1-m-x ≤ 0) :
    Z*(P d m r s x + P d m s r (1-m-x)) ≤ C Z d m r s x := by
  have zp : 0 ≤ Z := by omega
  by_cases h : m = 1
  · subst m
    rw [show x = 0 by omega]
    norm_num [P, C, line]
    have u : 0 ≤ (2*d+r+s-4)*Z - 10*(s-r)^2 := by
      have h₁ : 0 ≤ (2*d+r+s-4-3*(r+s))*Z := mul_nonneg (by omega) zp
      have h₂ : 0 ≤ (r+s)*(Z-5*(r+s)) := mul_nonneg (by omega) (by omega)
      nlinarith only [h₁,h₂,mul_nonneg hr hs,sq_nonneg (r+s)]
    rw [e] at u ⊢
    linarith only [u]
  have a := atZero Z d m r s hr hs hw hd hz (by omega) e
  have b := atZero Z d m s r hs hr (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases ex : x = 0
  · rw [ex]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ zp) a
    unfold P
    split_ifs <;> omega
  by_cases ey : 1-m-x = 0
  · rw [reflectC Z d m r s x e, ey]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ zp) b
    unfold P
    split_ifs <;> omega
  have upper : P d m r s x + P d m s r (1-m-x) ≤ r+s := by
    unfold P
    split_ifs <;> omega
  refine le_trans (mul_le_mul_of_nonneg_left upper zp) ?_
  by_cases sign : 16*(s-r)*Z-20*m*(s-r) ≤ 0
  · exact (mul_le_mul_of_nonneg_left (by omega : r+s ≤ r+5*s) zp).trans
      (a.trans (slope Z d m r s x hx sign))
  rw [reflectC Z d m r s x e]
  exact (mul_le_mul_of_nonneg_left (by omega : r+s ≤ s+5*r) zp).trans
    (b.trans (slope Z d m s r (1-m-x) hu (by linarith only [sign])))

def folded (Z d m r s z : ℤ) :=
  P d m r s (d-s-z) + P d m s r (d-r-(Z-z))

theorem endpoints (Z d m r s : ℤ) (hr : 0 ≤ r) (_hs : 0 ≤ s)
    (hd : r+s+2 ≤ d) (hm : 1 ≤ m) (e : Z = 2*d+m-1-(r+s)) :
    folded Z d m r s 0 = line d m r s (d-s) := by
  unfold folded
  rw [show P d m s r (d-r-(Z-0)) = 0 from if_pos (by omega), add_zero, sub_zero]
  unfold P
  split_ifs <;> omega

theorem chord (Z d m r s z : ℤ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hw : 1 ≤ r+s)
    (hd : r+s+2 ≤ d) (hz : 5*(r+s)+2 ≤ Z) (hm : 1 ≤ m)
    (e : Z = 2*d+m-1-(r+s)) (hl : 0 ≤ z) (hu : z ≤ Z) :
    Z*folded Z d m r s z ≤
      (Z-z)*folded Z d m r s 0 + z*folded Z d m r s Z := by
  have sw : folded Z d m r s Z = folded Z d m s r 0 := by
    unfold folded
    rw [sub_self, sub_zero, sub_zero, add_comm]
  rw [sw, endpoints Z d m r s hr hs hd hm e,
    endpoints Z d m s r hs hr (by omega) hm (by omega)]
  have ec : (Z-z)*line d m r s (d-s) + z*line d m s r (d-r) = C Z d m r s (d-s-z) := by
    rw [e]
    unfold C line
    ring
  rw [ec]
  unfold folded
  let x := d-s-z
  have ex : d-r-(Z-z) = 1-m-x := by unfold x; omega
  rw [ex]
  by_cases h : 1 ≤ x
  · exact side Z d m r s x hr hs hw hd hz hm e h (by unfold x; omega)
  by_cases j : 1 ≤ 1-m-x
  · rw [add_comm (P _ _ _ _ _), reflectC Z d m r s x e]
    have a := side Z d m s r (1-m-x) hs hr (by omega) (by omega) (by omega)
      hm (by omega) j (by unfold x; omega)
    rw [show 1-m-(1-m-x) = x by omega] at a
    exact a
  exact central Z d m r s x hr hs hw hd hz hm e (by omega) (by omega)

theorem summed_chord {ι : Type*} (I : Finset ι) (z : ι → ℤ) (Z d m r s : ℤ)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hw : 1 ≤ r+s)
    (hd : r+s+2 ≤ d) (hz : 5*(r+s)+2 ≤ Z) (hm : 1 ≤ m)
    (e : Z = 2*d+m-1-(r+s)) (hl : ∀ i ∈ I, 0 ≤ z i ∧ z i ≤ Z)
    (hc : (I.card : ℤ) = r+s+2) (ht : ∑ i ∈ I, z i = (r+1)*Z) :
    ∑ i ∈ I, folded Z d m r s (z i) ≤
      (s+1)*folded Z d m r s 0 + (r+1)*folded Z d m r s Z := by
  apply le_of_mul_le_mul_left _ (by omega : 0 < Z)
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun i hi =>
    chord Z d m r s (z i) hr hs hw hd hz hm e (hl i hi).1 (hl i hi).2) ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_sub_distrib,
    Finset.sum_const, nsmul_eq_mul, ht, hc]
  exact le_of_eq (by ring)

def bin4 (i : ℤ) : ℤ :=
  if i < 0 then 0 else if i = 0 then 1 else if i = 1 then 5
  else if i = 2 then 11 else if i = 3 then 15 else 16

theorem four_cap (i j : ℤ) (h : i+j ≤ 3) : bin4 i + bin4 j ≤ 16 := by
  unfold bin4
  split_ifs <;> omega

theorem four_grouped (i j : ℤ) (h : i+j ≤ 3) (hi : 4 ≤ i) :
    bin4 i + bin4 j = 16 := by
  unfold bin4
  split_ifs <;> omega

end WangSorting.PairChord
