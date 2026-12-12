import OrdinaryBox
import MixedTrace
import SeparatedBlocks

/-! The boundary comparison as a signed inequality on four ordinary word counts.
The subtracted radii use a zero contribution when the radius would be negative. -/
namespace WangSorting.WordDifference
open WangSorting.BoxSign WangSorting.BlockPolynomials WangSorting.RunLift
  WangSorting.OrdinaryBox WangSorting.SeparatedBlocks WangSorting.MixedTrace
  Finset Polynomial

set_option maxHeartbeats 2400000
noncomputable section

def V (r h off : ℕ) (u : List Bool) : ℤ :=
  if off ≤ h then
    (WangEight.Original.volume u.length (2*(r+1)) (h-off) (WangSorting.asWord u) : ℤ)
  else 0

def reg (r h : ℕ) (u : List Bool) (s : ℕ) :=
  V r h 0 (true :: (u ++ (true :: List.replicate (s+2) false))) -
  V r h 1 (u ++ (true :: List.replicate (s+1) false)) -
  V r h 1 (true :: (u ++ List.replicate (s+1) false)) +
  V r h 2 (u ++ List.replicate s false)

def bal (r h : ℕ) (u : List Bool) :=
  V r h 0 (true :: (u ++ [false,true,false])) -
  V r h 1 (u ++ [false,true]) -
  V r h 1 (true :: (u ++ [false])) +
  V r h 2 u

theorem shift_t (r h : ℕ) (p : Poly) : box (r+1) h (t^2*p) = box r h p := by
  unfold box t
  rw [sum_range_succ']
  simp only [mul_zero,coeff_X_pow_mul',show ¬2 ≤ (0:ℕ) by omega, ↓reduceIte,coeff_zero,
    sum_const_zero,add_zero]
  apply sum_congr rfl
  intro j _
  rw [if_pos (show 2 ≤ 2*(j+1) by omega),show 2*(j+1)-2=2*j by omega]

theorem shift_z (r h off : ℕ) (p : Poly) :
    box r h (z^off*p) = if off ≤ h then box r (h-off) p else 0 := by
  simp only [box,z,← map_pow,coeff_C_mul,coeff_X_pow_mul']
  by_cases e : off ≤ h
  · rw [if_pos e]
    apply sum_congr rfl
    intro j _
    rw [show h+1=off+(h-off+1) by omega,sum_range_add]
    have eq : (∑ d ∈ range off,
        if off ≤ d then (p.coeff (2*j)).coeff (d-off) else 0) = 0 := by
      apply sum_eq_zero
      intro d hd
      rw [if_neg (not_le.mpr (mem_range.mp hd))]
    rw [eq,zero_add]
    simp
  rw [if_neg e]
  apply sum_eq_zero
  intro j _
  apply sum_eq_zero
  intro d hd
  rw [mem_range] at hd
  rw [if_neg (by omega : ¬off ≤ d)]

theorem volume_box (r h off : ℕ) (u : List Bool) (hn : off ≤ h → 0 < u.length) :
    V r h off u = box (r+1) h (z^off*tr (mat t z u)) := by
  rw [V,shift_z]
  split
  · next e => exact (ordinary u (hn e) (r+1) (h-off)).symm
  · rfl

theorem regular_eq (u : List Bool) (s r h : ℕ) (radius : 2*h ≤ u.length+s+2) :
    reg r h u s = box r h (between (flip (mat t z u)) s) := by
  unfold reg
  rw [volume_box _ _ _ _ (by simp),volume_box _ _ _ _ (by simp),
    volume_box _ _ _ _ (by simp),volume_box _ _ _ _ (by simp; omega),
    ← box_sub,← box_sub,← box_add,← shift_t r h,between,zeros,← MixedTrace.regular]
  simp only [mat_append,mat_replicate,mat,pow_zero,pow_one,one_mul,assoc]

theorem balanced_eq (u : List Bool) (r h : ℕ) (radius : 2*h ≤ u.length+2) :
    bal r h u = box r h (last (flip (mat t z u))) := by
  unfold bal
  rw [volume_box _ _ _ _ (by simp),volume_box _ _ _ _ (by simp),
    volume_box _ _ _ _ (by simp),volume_box _ _ _ _ (by omega),
    ← box_sub,← box_sub,← box_add,← shift_t r h,last,← MixedTrace.balanced]
  simp only [mat_append,mat,pow_zero,pow_one,one_mul,assoc,mul_unit]

def pattern (i a j b k : ℕ) :=
  List.replicate i true ++ List.replicate a false ++ List.replicate j true ++
    List.replicate b false ++ List.replicate k true

/-- Two zero blocks separated by ones, any two pads and any nonnegative tail. -/
theorem two_blocks (i a j b k s r h : ℕ) (radius : 2*h ≤ i+a+j+b+k+s+2) :
    reg r h (pattern i a j b k) s ≤
      reg r h (List.replicate (i+j+k) true) (a+b+s) := by
  rw [regular_eq _ _ _ _ (by simp [pattern];omega),regular_eq _ _ _ _ (by simp;omega)]
  simp only [pattern,mat_append,mat_replicate,flip_mul,flip_rp,
    Bool.not_true,Bool.not_false]
  exact SeparatedBlocks.regular i a j b k s r h radius

/-- When the last interior zero supplies the missing boundary step,
the remaining word is the same pattern with no final pad. -/
theorem two_blocks_return (i a j b r h : ℕ) (radius : 2*h ≤ i+a+j+b+2) :
    bal r h (pattern i a j b 0) ≤
      reg r h (List.replicate (i+j) true) (a+b) := by
  rw [balanced_eq _ _ _ (by simp [pattern];omega),regular_eq _ _ _ _ (by simp;omega)]
  simp only [pattern,List.replicate_zero,List.append_nil,mat_append,mat_replicate,flip_mul,
    flip_rp,Bool.not_true,Bool.not_false]
  exact SeparatedBlocks.balanced i a j b r h radius

end

end WangSorting.WordDifference
