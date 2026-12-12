import ArcCharge

/-! The sparse signed comparison. All radii with 1 ≤ d and 2*d < n-1.
The input is an arc table on cyclic labels and a matched table of four-site scores.
The transfer from binary words, including the matching, is written separately. -/
namespace WangSorting.SparseSign
open WangSorting.PairChord WangSorting.ArcCharge
set_option maxHeartbeats 3000000

def deficit {ι : Type*} [Fintype ι] (z : ℤ → ι → ℤ) (W d m s : ℤ) :=
  (s+1)*P d m (W-s) s (d-s) - ∑ i, P d m (W-s) s (d-s-z s i)

theorem large_pair {ι : Type*} [Fintype ι] (z : ℤ → ι → ℤ) (W Z d m s : ℤ)
    (hw : 1 ≤ W) (hd : W+2 ≤ d) (hz : 5*W+2 ≤ Z) (hm : 1 ≤ m)
    (e : Z+W+1-2*d = m) (hc : (Fintype.card ι : ℤ) = W+2)
    (hs : s ∈ Finset.Icc 0 W) (bounds : ∀ i, 0 ≤ z s i ∧ z s i ≤ Z)
    (mass : ∑ i, (Z-z s i) = (s+1)*Z)
    (rev : Equiv.Perm ι) (flip : ∀ i, z (W-s) (rev i) = Z-z s i) :
    0 ≤ deficit z W d m s + deficit z W d m (W-s) := by
  obtain ⟨_,_⟩ := Finset.mem_Icc.mp hs
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hc] at mass
  have a := summed_chord Finset.univ (z s) Z d m (W-s) s (by omega) (by omega)
    (by omega) (by omega) (by omega) hm (by omega) (fun i _ => bounds i)
    (by rw [Finset.card_univ, hc]; omega) (by linarith only [mass])
  have f : (∑ i, P d m s (W-s) (d-(W-s)-z (W-s) i)) =
      ∑ i, P d m s (W-s) (d-(W-s)-(Z-z s i)) := by
    rw [← Equiv.sum_comp rev (fun i => P d m s (W-s) (d-(W-s)-z (W-s) i))]
    simp only [flip]
  have left0 : P d m (W-s) s (d-s-Z) = 0 := if_pos (by omega)
  have right0 : P d m s (W-s) (d-(W-s)-Z) = 0 := if_pos (by omega)
  unfold folded at a
  rw [Finset.sum_add_distrib] at a
  simp only [sub_self,sub_zero,left0,right0,add_zero,zero_add] at a
  unfold deficit
  rw [show W-(W-s) = s by omega, f]
  linarith only [a]

theorem paired_sum (f : ℤ → ℤ) (W : ℤ)
    (h : ∀ s ∈ Finset.Icc 0 W, 0 ≤ f s + f (W-s)) : 0 ≤ ∑ s ∈ Finset.Icc 0 W, f s := by
  have e : (∑ s ∈ Finset.Icc 0 W, f (W-s)) = ∑ s ∈ Finset.Icc 0 W, f s := by
    apply Finset.sum_nbij' (fun s => W-s) (fun s => W-s)
    all_goals intros; simp_all only [Finset.mem_Icc] <;> first | rfl | omega
  have u := Finset.sum_nonneg h
  rw [Finset.sum_add_distrib,e] at u
  omega

theorem lower_terms {ι : Type*} [Fintype ι] (z : ℤ → ι → ℤ)
    (prev : Equiv.Perm ι) (rev : ℤ → Equiv.Perm ι) (W Z d m : ℤ)
    (hw : 1 ≤ W) (hd : 1 ≤ d) (hz : 7*W+6 ≤ Z) (hm : 1 ≤ m)
    (e : Z+W+1-2*d = m) (hc : (Fintype.card ι : ℤ) = W+2)
    (bounds : ∀ s ∈ Finset.Icc 0 W, ∀ i, 0 ≤ z s i ∧ z s i ≤ Z)
    (mass : ∀ s ∈ Finset.Icc 0 W, ∑ i, (Z-z s i) = (s+1)*Z)
    (flip : ∀ s ∈ Finset.Icc 0 W, ∀ i, z (W-s) (rev s i) = Z-z s i)
    (geom : d ≤ W → ∀ i, z d i ≤ z (d-1) i ∧ z d i ≤ z (d-1) (prev i) ∧
      z (d-1) i + z (d-1) (prev i) ≤ Z + z d i) :
    0 ≤ ∑ s ∈ Finset.Icc 0 W, deficit z W d m s := by
  by_cases h : d ≤ W+1
  · unfold deficit
    rw [Finset.sum_sub_distrib]
    exact sub_nonneg.mpr (smaller_radii prev z W Z d m hw hd h e hz bounds geom mass)
  apply paired_sum
  intro s hs
  exact large_pair z W Z d m s hw (by omega) (by omega) hm e hc hs
    (bounds s hs) (mass s hs) (rev s) (flip s hs)

theorem bin_mono (x y : ℤ) (h : x ≤ y) : bin4 x ≤ bin4 y := by
  unfold bin4
  split_ifs <;> omega

theorem bin_move (i j x y : ℤ) (h : i+j ≤ 3) (e : i+j = x+y)
    (a : j ≤ i) (b : i ≤ x) : bin4 i + bin4 j ≤ bin4 x + bin4 y := by
  by_cases t : j < 0
  · have f : bin4 j = 0 := if_pos t
    have g : bin4 y = 0 := if_pos (by omega)
    rw [f,g]
    exact add_le_add_left (bin_mono i x b) 0
  have hj : j ≤ 1 := by omega
  have hi : 0 ≤ i := by omega
  have hu : i ≤ 3 := by omega
  interval_cases j <;> interval_cases i <;> norm_num [bin4] <;> split_ifs <;> omega

def top (W Z d p : ℤ) := bin4 (d-W+p) + bin4 (d-W+(W+2-Z-p))

theorem matched_four (W Z d p L : ℤ) (h : 2*d < Z+W+2)
    (bound : max p (W+2-Z-p) ≤ L) : top W Z d p ≤ top W Z d L := by
  have h₁ := max_le_iff.mp bound
  unfold top
  by_cases e : W+2-Z-p ≤ p
  · exact bin_move _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  rw [add_comm (bin4 (d-W+p))]
  exact bin_move _ _ _ _ (by omega) (by omega) (by omega) (by omega)

theorem sparse_sign {ι κ : Type*} [Fintype ι] [Fintype κ] (z : ℤ → ι → ℤ)
    (prev : Equiv.Perm ι) (rev : ℤ → Equiv.Perm ι) (W Z d m : ℤ)
    (hw : 1 ≤ W) (hd : 1 ≤ d) (hz : 7*W+6 ≤ Z) (hm : 1 ≤ m)
    (e : Z+W+1-2*d = m) (hc : (Fintype.card ι : ℤ) = W+2)
    (bounds : ∀ s ∈ Finset.Icc 0 W, ∀ i, 0 ≤ z s i ∧ z s i ≤ Z)
    (mass : ∀ s ∈ Finset.Icc 0 W, ∑ i, (Z-z s i) = (s+1)*Z)
    (flip : ∀ s ∈ Finset.Icc 0 W, ∀ i, z (W-s) (rev s i) = Z-z s i)
    (geom : d ≤ W → ∀ i, z d i ≤ z (d-1) i ∧ z d i ≤ z (d-1) (prev i) ∧
      z (d-1) i + z (d-1) (prev i) ≤ Z + z d i)
    (p L : κ → ℤ) (match4 : Equiv.Perm κ)
    (bound : ∀ i, max (p i) (W+2-Z-p i) ≤ L (match4 i)) :
    0 ≤ (∑ s ∈ Finset.Icc 0 W, deficit z W d m s) +
      ((∑ i, top W Z d (L i)) - ∑ i, top W Z d (p i)) := by
  apply add_nonneg (lower_terms z prev rev W Z d m hw hd hz hm e hc bounds mass flip geom)
  apply sub_nonneg.mpr
  rw [← Equiv.sum_comp match4 (fun i => top W Z d (L i))]
  exact Finset.sum_le_sum fun i _ => matched_four _ _ _ _ _ (by omega) (bound i)

end WangSorting.SparseSign
