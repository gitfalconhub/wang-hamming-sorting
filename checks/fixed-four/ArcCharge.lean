import PairChord

/-! The smaller-radius range. The compensation goes to the two arcs obtained by
extending one endpoint by one minority site. No assumption on gap sizes. -/
namespace WangSorting.ArcCharge
open WangSorting.PairChord
set_option maxHeartbeats 3000000

def loss (Z d m r s z : ℤ) :=
  (Z-z)*P d m r s (d-s) - Z*P d m r s (d-s-z)

def credit (Z W z : ℤ) := if z = 0 then 0 else W*(Z-z)

theorem step (d m r s x y : ℤ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hd : d ≤ r+s+1) (hm : 6*(r+s)+5 ≤ m) (hx : 1 ≤ x) (h : x ≤ y) :
    (y-x)*(m+15*s) ≤ P d m r s y - P d m r s x := by
  by_cases a : x = y
  · rw [a]; simp
  by_cases b : x = 1
  · subst x
    have h₁ : 0 ≤ (y-2)*(3*m+s-16*r) := mul_nonneg (by omega) (by omega)
    have h₂ : 0 ≤ 2*m-d-11*r := by omega
    have h₃ : P d m r s y ≥ line d m r s y - r := by
      unfold P
      split_ifs <;> omega
    have h₄ : P d m r s 1 = m-3*d+17*s-6*r := by unfold P; norm_num
    rw [h₄]
    unfold line at h₃
    linarith only [h₁,h₂,h₃]
  have h₁ : 0 ≤ (y-x)*(3*m+s-16*r) := mul_nonneg (by omega) (by omega)
  have h₂ : P d m r s x ≤ line d m r s x := by unfold P; split_ifs <;> omega
  have h₃ : P d m r s y = line d m r s y := by unfold P; split_ifs <;> omega
  rw [h₃]
  unfold line at h₂ ⊢
  linarith only [h₁,h₂]

theorem positive (Z d m r s z : ℤ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hd : d ≤ r+s+1) (hm : 6*(r+s)+5 ≤ m) (hz : 7*(r+s)+6 ≤ Z)
    (hl : 0 ≤ z) (hx : 1 ≤ d-s-z) : 0 ≤ loss Z d m r s z := by
  have f := step d m r s (d-s-z) (d-s) hr hs hd hm hx (by omega)
  rw [show d-s-(d-s-z) = z by ring] at f
  have g : P d m r s (d-s-z) ≤ (Z-z)*(m+15*s) := by
    by_cases a : d-s-z = 1
    · rw [a, show P d m r s 1 = m-3*d+17*s-6*r by unfold P; norm_num]
      have u : 0 ≤ (Z-z-2)*(m+15*s) := mul_nonneg (by omega) (by omega)
      have v : 0 ≤ m+3*d+13*s+6*r := by omega
      linarith only [u,v]
    have e : P d m r s (d-s-z) ≤ line d m r s (d-s-z) := by
      unfold P; split_ifs <;> omega
    unfold line at e
    have u : 0 ≤ (Z-z-4*(d-s-z))*(m+15*s) := mul_nonneg (by omega) (by omega)
    have v : 0 ≤ (11*s+4*r)*(d-s-z) := mul_nonneg (by omega) (by omega)
    have w : 0 ≤ d+m-4*r := by omega
    linarith only [e,u,v,w]
  unfold loss
  linarith only [mul_le_mul_of_nonneg_left f (by omega : 0 ≤ Z-z), mul_le_mul_of_nonneg_left g hl]

theorem nearZero (Z d m r s z : ℤ) (hs : 0 ≤ s) (hz : 7*(r+s)+6 ≤ Z)
    (hr : 0 ≤ r) (hd : d ≤ r+s+1) (hu : z ≤ Z) (hx : d-s-z ≤ 0) (hd0 : 0 ≤ d) :
    Z*P d m r s (d-s-z) ≤ (Z-z)*(12*s) := by
  by_cases h : d-s-z ≤ -2
  · rw [show P d m r s (d-s-z) = 0 from if_pos h, mul_zero]
    exact mul_nonneg (by omega) (by omega)
  have a : P d m r s (d-s-z) ≤ 6*s := by unfold P; split_ifs <;> omega
  exact (mul_le_mul_of_nonneg_left a (by omega : 0 ≤ Z)).trans
    (by linarith only [mul_nonneg (by omega : 0 ≤ Z-2*z) hs])

theorem regular (Z d m r s z : ℤ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hd : d ≤ r+s+1) (hm : 6*(r+s)+5 ≤ m) (hz : 7*(r+s)+6 ≤ Z)
    (hl : 0 ≤ z) (hu : z ≤ Z) (h : d-s ≠ 0) (j : d-s ≠ 1) :
    0 ≤ loss Z d m r s z := by
  by_cases a : z = 0
  · simp [a, loss]
  by_cases b : d-s < 0
  · have e : P d m r s (d-s-z) = 0 := if_pos (by omega)
    have f : 0 ≤ P d m r s (d-s) := by unfold P; split_ifs <;> omega
    unfold loss
    rw [e, mul_zero, sub_zero]
    exact mul_nonneg (by omega) f
  by_cases c : 1 ≤ d-s-z
  · exact positive Z d m r s z hr hs hd hm hz hl c
  have u := step d m r s 2 (d-s) hr hs hd hm (by omega) (by omega)
  have v : 12*s ≤ P d m r s (d-s) := by
    rw [show P d m r s 2 = 4*m-4*d+32*s-17*r by unfold P line; norm_num; ring] at u
    have f : 0 ≤ (d-s-2)*(m+15*s) := mul_nonneg (by omega) (by omega)
    omega
  exact sub_nonneg.mpr ((nearZero Z d m r s z hs hz hr hd hu (by omega) (by omega)).trans
    (mul_le_mul_of_nonneg_left v (by omega)))

theorem charge (Z d m r s z : ℤ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hz : 7*(r+s)+6 ≤ Z) (hl : 0 ≤ z) (hu : z ≤ Z) (h : d = s) :
    -credit Z (r+s) z ≤ loss Z d m r s z := by
  subst d
  by_cases a : z = 0
  · simp [loss,credit,a]
  unfold loss credit
  rw [if_neg a, sub_self, show P s m r s 0 = -s+6*s-r by unfold P; norm_num]
  by_cases t : z = 1
  · rw [t, show P s m r s (0-1) = s by unfold P; norm_num]
    linarith only [mul_nonneg (by omega : 0 ≤ 5*Z-6) hs]
  rw [show P s m r s (0-z) = 0 from if_pos (by omega)]
  linarith only [mul_nonneg (by omega : 0 ≤ Z-z) hs]

theorem reserve (Z d m r s z : ℤ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hm : Z+(r+s)+1-2*d = m) (hz : 7*(r+s)+6 ≤ Z)
    (hl : 0 ≤ z) (hu : z ≤ Z) (h : d = s+1) :
    2 * credit Z (r+s) z ≤ loss Z d m r s z := by
  by_cases a : z = 0
  · simp [loss,credit,a]
  have b := nearZero Z d m r s z hs hz hr (by omega) hu (by omega) (by omega)
  have c : 2*(r+s)+12*s ≤ P d m r s (d-s) := by
    rw [show d-s = 1 by omega, show P d m r s 1 = m-3*d+17*s-6*r by unfold P; norm_num]
    omega
  unfold loss credit
  rw [if_neg a]
  linarith only [b, mul_le_mul_of_nonneg_left c (by omega : 0 ≤ Z-z)]

theorem cover (Z W a b c : ℤ) (hw : 0 ≤ W) (ha : 0 ≤ a)
    (hb : a ≤ b) (hc : a ≤ c) (h : b+c ≤ Z+a) :
    credit Z W a ≤ credit Z W b + credit Z W c := by
  unfold credit
  by_cases v : a = 0
  · rw [if_pos v]
    apply add_nonneg <;> split <;> first | exact le_rfl | exact mul_nonneg hw (by omega)
  rw [if_neg v, if_neg (by omega : b ≠ 0), if_neg (by omega : c ≠ 0)]
  linarith only [mul_le_mul_of_nonneg_left h hw]

theorem boundary_rows {ι : Type*} [Fintype ι] (prev : Equiv.Perm ι) (a b : ι → ℤ)
    (Z d m r : ℤ) (hr : 0 ≤ r) (hd : 1 ≤ d) (hm : Z+(r+d)+1-2*d = m)
    (hz : 7*(r+d)+6 ≤ Z) (geom : ∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ a i ≤ b (prev i) ∧
      b i + b (prev i) ≤ Z + a i) :
    0 ≤ (∑ i, loss Z d m r d (a i)) + ∑ i, loss Z d m (r+1) (d-1) (b i) := by
  have A : ∀ i, -credit Z (r+d) (a i) ≤ loss Z d m r d (a i) := by
    intro i
    obtain ⟨_,_,_,_⟩ := geom i
    exact charge Z d m r d (a i) hr (by omega) hz (by omega) (by omega) rfl
  have B : ∀ i, 2*credit Z (r+d) (b i) ≤ loss Z d m (r+1) (d-1) (b i) := by
    intro i
    obtain ⟨_,_,_,_⟩ := geom i
    have u := reserve Z d m (r+1) (d-1) (b i) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    rwa [show r+1+(d-1) = r+d by omega] at u
  have D : (∑ i, credit Z (r+d) (a i)) ≤
      ∑ i, (credit Z (r+d) (b i) + credit Z (r+d) (b (prev i))) := by
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨u,v,w,f⟩ := geom i
    exact cover Z (r+d) _ _ _ (by omega) u v w f
  rw [Finset.sum_add_distrib, Equiv.sum_comp prev (fun i => credit Z (r+d) (b i))] at D
  have J := Finset.sum_le_sum (s := Finset.univ) (fun i _ => A i)
  have K := Finset.sum_le_sum (s := Finset.univ) (fun i _ => B i)
  rw [Finset.sum_neg_distrib] at J
  rw [← Finset.mul_sum] at K
  linarith only [J,K,D]

theorem aggregate {ι : Type*} [Fintype ι] (prev : Equiv.Perm ι) (z : ℤ → ι → ℤ)
    (W Z d m : ℤ) (hw : 1 ≤ W) (hd : 1 ≤ d) (hu : d ≤ W+1)
    (hm : Z+W+1-2*d = m) (hz : 7*W+6 ≤ Z)
    (bounds : ∀ s ∈ Finset.Icc 0 W, ∀ i, 0 ≤ z s i ∧ z s i ≤ Z)
    (geom : d ≤ W → ∀ i, z d i ≤ z (d-1) i ∧ z d i ≤ z (d-1) (prev i) ∧
      z (d-1) i + z (d-1) (prev i) ≤ Z + z d i) :
    0 ≤ ∑ s ∈ Finset.Icc 0 W, ∑ i, loss Z d m (W-s) s (z s i) := by
  let I := Finset.Icc 0 W
  let f := fun s => ∑ i, loss Z d m (W-s) s (z s i)
  have reg : ∀ s ∈ I, s ≠ d → s ≠ d-1 → 0 ≤ f s := by
    intro s hs a b
    apply Finset.sum_nonneg
    intro i _
    obtain ⟨u,v⟩ := bounds s hs i
    have ⟨_,_⟩ := Finset.mem_Icc.mp hs
    exact regular Z d m (W-s) s _ (by omega) (by omega) (by omega) (by omega)
      (by omega) u v (by omega) (by omega)
  have e : d-1 ∈ I := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  change 0 ≤ ∑ s ∈ I, f s
  rw [← Finset.add_sum_erase I f e]
  by_cases c : d ≤ W
  · have t : d ∈ I := Finset.mem_Icc.mpr ⟨by omega,c⟩
    have v : d ∈ I.erase (d-1) := Finset.mem_erase.mpr ⟨by omega,t⟩
    rw [← Finset.add_sum_erase _ f v, ← add_assoc, add_comm (f (d-1))]
    apply add_nonneg
    · unfold f
      rw [show W-(d-1) = W-d+1 by omega]
      exact boundary_rows prev (z d) (z (d-1)) Z d m (W-d) (by omega) hd (by omega)
        (by omega) (fun i => ⟨(bounds d t i).1, geom c i⟩)
    · apply Finset.sum_nonneg
      intro s hs
      obtain ⟨a,h⟩ := Finset.mem_erase.mp hs
      obtain ⟨b,h'⟩ := Finset.mem_erase.mp h
      exact reg s h' a b
  apply add_nonneg
  · apply Finset.sum_nonneg
    intro i _
    obtain ⟨u,v⟩ := bounds (d-1) e i
    have A := reserve Z d m (W-(d-1)) (d-1) _ (by omega) (by omega) (by omega)
      (by omega) u v (by omega)
    refine le_trans ?_ A
    unfold credit
    split
    · simp
    · exact mul_nonneg (by omega) (mul_nonneg (by omega) (by omega))
  apply Finset.sum_nonneg
  intro s hs
  obtain ⟨b,h⟩ := Finset.mem_erase.mp hs
  have v := (Finset.mem_Icc.mp h).2
  exact reg s h (by omega) b

theorem smaller_radii {ι : Type*} [Fintype ι] (prev : Equiv.Perm ι) (z : ℤ → ι → ℤ)
    (W Z d m : ℤ) (hw : 1 ≤ W) (hd : 1 ≤ d) (hu : d ≤ W+1)
    (hm : Z+W+1-2*d = m) (hz : 7*W+6 ≤ Z)
    (bounds : ∀ s ∈ Finset.Icc 0 W, ∀ i, 0 ≤ z s i ∧ z s i ≤ Z)
    (geom : d ≤ W → ∀ i, z d i ≤ z (d-1) i ∧ z d i ≤ z (d-1) (prev i) ∧
      z (d-1) i + z (d-1) (prev i) ≤ Z + z d i)
    (mass : ∀ s ∈ Finset.Icc 0 W, ∑ i, (Z-z s i) = (s+1)*Z) :
    (∑ s ∈ Finset.Icc 0 W, ∑ i, P d m (W-s) s (d-s-z s i)) ≤
    ∑ s ∈ Finset.Icc 0 W, (s+1)*P d m (W-s) s (d-s) := by
  have a := aggregate prev z W Z d m hw hd hu hm hz bounds geom
  apply le_of_mul_le_mul_left _ (by omega : 0 < Z)
  apply sub_nonneg.mp
  rw [Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  refine a.trans (le_of_eq (Finset.sum_congr rfl ?_))
  intro s hs
  unfold loss
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, mass s hs]
  ring

end WangSorting.ArcCharge
