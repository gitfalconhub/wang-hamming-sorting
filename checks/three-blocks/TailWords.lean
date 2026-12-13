import FreeTail
namespace WangSorting.FreeTail
open WangSorting.BlockPolynomials WangSorting.IntervalCone WangSorting.RunLift
open WangSorting.BoxSign WangSorting.SeparatedBlocks WangSorting.OrdinaryBox
open WangSorting.WordDifference WangSorting.MixedTrace Polynomial
variable {R : Type*} [CommRing R]
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000

theorem lifted (t z : R) (a j b k c s : ℕ) :
    ∃ p : R, 4*(eight (F t z) (rp false t z j) (rp false t z k) (F t z) (rp false t z a) (rp false t z b) (rp false t z c) (rp false t z s) -
        eight (F t z) (rp true t z a) (rp false t z j) (rp true t z b) (rp false t z k) (rp true t z c) (F t z) (rp false t z s)) =
      (1-z)^2*(1-t^2)*p ∧ Pos t z (a+j+b+k+c+s+2) p := by
  rw [show a+j+b+k+c+s+2 = a+(j+b+k+c+s+2) by omega]
  refine lift_run t z true (fun u v =>
        4*(eight (F t z) (rp false t z j) (rp false t z k) (F t z) u (rp false t z b) (rp false t z c) (rp false t z s) -
        eight (F t z) v (rp false t z j) (rp true t z b) (rp false t z k) (rp true t z c) (F t z) (rp false t z s))) ?_ a (j+b+k+c+s+2) ?_
  · intro x y u v r
    simp only [eight,mul_joint_left,mul_joint_right,tr_joint]
    ring
  intro a₀ _
  rw [show a₀+(j+b+k+c+s+2) = j+(a₀+b+k+c+s+2) by omega]
  refine lift_run t z false (fun u v =>
        4*(eight (F t z) u (rp false t z k) (F t z) (comp false t z a₀) (rp false t z b) (rp false t z c) (rp false t z s) -
        eight (F t z) (comp true t z a₀) v (rp true t z b) (rp false t z k) (rp true t z c) (F t z) (rp false t z s))) ?_ j (a₀+b+k+c+s+2) ?_
  · intro x y u v r
    simp only [eight,mul_joint_left,mul_joint_right,tr_joint]
    ring
  intro j₀ _
  rw [show j₀+(a₀+b+k+c+s+2) = b+(a₀+j₀+k+c+s+2) by omega]
  refine lift_run t z true (fun u v =>
        4*(eight (F t z) (comp false t z j₀) (rp false t z k) (F t z) (comp false t z a₀) u (rp false t z c) (rp false t z s) -
        eight (F t z) (comp true t z a₀) (comp false t z j₀) v (rp false t z k) (rp true t z c) (F t z) (rp false t z s))) ?_ b (a₀+j₀+k+c+s+2) ?_
  · intro x y u v r
    simp only [eight,mul_joint_left,mul_joint_right,tr_joint]
    ring
  intro b₀ _
  rw [show b₀+(a₀+j₀+k+c+s+2) = k+(a₀+j₀+b₀+c+s+2) by omega]
  refine lift_run t z false (fun u v =>
        4*(eight (F t z) (comp false t z j₀) u (F t z) (comp false t z a₀) (comp false t z b₀) (rp false t z c) (rp false t z s) -
        eight (F t z) (comp true t z a₀) (comp false t z j₀) (comp true t z b₀) v (rp true t z c) (F t z) (rp false t z s))) ?_ k (a₀+j₀+b₀+c+s+2) ?_
  · intro x y u v r
    simp only [eight,mul_joint_left,mul_joint_right,tr_joint]
    ring
  intro k₀ _
  rw [show k₀+(a₀+j₀+b₀+c+s+2) = c+(a₀+j₀+b₀+k₀+s+2) by omega]
  refine lift_run t z true (fun u v =>
        4*(eight (F t z) (comp false t z j₀) (comp false t z k₀) (F t z) (comp false t z a₀) (comp false t z b₀) u (rp false t z s) -
        eight (F t z) (comp true t z a₀) (comp false t z j₀) (comp true t z b₀) (comp false t z k₀) v (F t z) (rp false t z s))) ?_ c (a₀+j₀+b₀+k₀+s+2) ?_
  · intro x y u v r
    simp only [eight,mul_joint_left,mul_joint_right,tr_joint]
    ring
  intro c₀ _
  rw [show c₀+(a₀+j₀+b₀+k₀+s+2) = s+(a₀+j₀+b₀+k₀+c₀+2) by omega]
  refine lift_run t z false (fun u v =>
        4*(eight (F t z) (comp false t z j₀) (comp false t z k₀) (F t z)
          (comp false t z a₀) (comp false t z b₀) (comp false t z c₀) u -
        eight (F t z) (comp true t z a₀) (comp false t z j₀) (comp true t z b₀)
          (comp false t z k₀) (comp true t z c₀) (F t z) v)) ?_ s (a₀+j₀+b₀+k₀+c₀+2) ?_
  · intro x y u v r
    simp only [eight,mul_joint_right,tr_joint]
    ring
  intro s₀ _
  rw [show s₀+(a₀+j₀+b₀+k₀+c₀+2) = a₀+j₀+b₀+k₀+c₀+s₀+2 by omega]
  exact sign t z a₀ j₀ b₀ k₀ c₀ s₀

noncomputable section

def middle (a j b k c : ℕ) :=
  mul (mul (mul (mul (ones a) (zeros j)) (ones b)) (zeros k)) (ones c)

theorem linear (a j b k c s r h : ℕ) (radius : 2*h ≤ a+j+b+k+c+s+2) :
    box r h (between (middle a j b k c) s) ≤
      box r h (between (zeros (j+k)) (a+b+c+s)) := by
  have g := lifted t z a j b k c s
  simp only [eight,assoc] at g
  apply ThreeReturn.fourBox _ _ _ _ _ radius
  simp only [between,middle,zeros,ones,rp_add,assoc]
  exact g

theorem three_blocks_tail (a j b k c s r h : ℕ) (radius : 2*h ≤ a+j+b+k+c+s+2) :
    reg r h (List.replicate a false ++ List.replicate j true ++ List.replicate b false ++
      List.replicate k true ++ List.replicate c false) s ≤
    reg r h (List.replicate (j+k) true) (a+b+c+s) := by
  rw [regular_eq _ _ _ _ (by simp;omega),regular_eq _ _ _ _ (by simp;omega)]
  simp only [mat_append,mat_replicate,flip_mul,flip_rp,Bool.not_true,Bool.not_false]
  exact linear a j b k c s r h radius

#print axioms three_blocks_tail
end
end WangSorting.FreeTail
