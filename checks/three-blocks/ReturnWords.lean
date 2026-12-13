import ThreeReturn
import WordDifference

namespace WangSorting.ThreeReturn
open WangSorting.IntervalCone WangSorting.RunLift WangSorting.BlockPolynomials
open WangSorting.BoxSign WangSorting.SeparatedBlocks WangSorting.OrdinaryBox
open WangSorting.WordDifference WangSorting.MixedTrace Polynomial
variable {R : Type*} [CommRing R]
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

theorem liftThree (t z : R) (i a j b k c : ℕ) :
    ∃ p : R, 4*(eight (F t z) (rp false t z i) (rp false t z j) (rp false t z k) (F t z) (rp false t z a) (rp false t z b) (rp false t z c) -
        eight (F t z) (rp false t z i) (rp true t z a) (rp false t z j) (rp true t z b) (rp false t z k) (rp true t z c) (G t z)) =
        (1-z)^2*(1-t^2)*p ∧ Pos t z (i+a+j+b+k+c+2) p := by
  rw [show i+a+j+b+k+c+2 = i+(a+j+b+k+c+2) by omega]
  refine lift_run t z false (fun u v =>
        4*(eight (F t z) u (rp false t z j) (rp false t z k) (F t z) (rp false t z a) (rp false t z b) (rp false t z c) -
        eight (F t z) v (rp true t z a) (rp false t z j) (rp true t z b) (rp false t z k) (rp true t z c) (G t z))) ?_ i (a+j+b+k+c+2) ?_
  · intro x y u v r
    simp only [eight,mul_joint_left,mul_joint_right,tr_joint]
    ring
  intro i₀ _
  rw [show i₀+(a+j+b+k+c+2) = a+(i₀+j+b+k+c+2) by omega]
  refine lift_run t z true (fun u v =>
        4*(eight (F t z) (comp false t z i₀) (rp false t z j) (rp false t z k) (F t z) u (rp false t z b) (rp false t z c) -
        eight (F t z) (comp false t z i₀) v (rp false t z j) (rp true t z b) (rp false t z k) (rp true t z c) (G t z))) ?_ a (i₀+j+b+k+c+2) ?_
  · intro x y u v r
    simp only [eight,mul_joint_left,mul_joint_right,tr_joint]
    ring
  intro a₀ _
  rw [show a₀+(i₀+j+b+k+c+2) = j+(i₀+a₀+b+k+c+2) by omega]
  refine lift_run t z false (fun u v =>
        4*(eight (F t z) (comp false t z i₀) u (rp false t z k) (F t z) (comp false t z a₀) (rp false t z b) (rp false t z c) -
        eight (F t z) (comp false t z i₀) (comp true t z a₀) v (rp true t z b) (rp false t z k) (rp true t z c) (G t z))) ?_ j (i₀+a₀+b+k+c+2) ?_
  · intro x y u v r
    simp only [eight,mul_joint_left,mul_joint_right,tr_joint]
    ring
  intro j₀ _
  rw [show j₀+(i₀+a₀+b+k+c+2) = b+(i₀+a₀+j₀+k+c+2) by omega]
  refine lift_run t z true (fun u v =>
        4*(eight (F t z) (comp false t z i₀) (comp false t z j₀) (rp false t z k) (F t z) (comp false t z a₀) u (rp false t z c) -
        eight (F t z) (comp false t z i₀) (comp true t z a₀) (comp false t z j₀) v (rp false t z k) (rp true t z c) (G t z))) ?_ b (i₀+a₀+j₀+k+c+2) ?_
  · intro x y u v r
    simp only [eight,mul_joint_left,mul_joint_right,tr_joint]
    ring
  intro b₀ _
  rw [show b₀+(i₀+a₀+j₀+k+c+2) = k+(i₀+a₀+j₀+b₀+c+2) by omega]
  refine lift_run t z false (fun u v =>
        4*(eight (F t z) (comp false t z i₀) (comp false t z j₀) u (F t z) (comp false t z a₀) (comp false t z b₀) (rp false t z c) -
        eight (F t z) (comp false t z i₀) (comp true t z a₀) (comp false t z j₀) (comp true t z b₀) v (rp true t z c) (G t z))) ?_ k (i₀+a₀+j₀+b₀+c+2) ?_
  · intro x y u v r
    simp only [eight,mul_joint_left,mul_joint_right,tr_joint]
    ring
  intro k₀ _
  rw [show k₀+(i₀+a₀+j₀+b₀+c+2) = c+(i₀+a₀+j₀+b₀+k₀+2) by omega]
  refine lift_run t z true (fun u v =>
        4*(eight (F t z) (comp false t z i₀) (comp false t z j₀) (comp false t z k₀) (F t z) (comp false t z a₀) (comp false t z b₀) u -
        eight (F t z) (comp false t z i₀) (comp true t z a₀) (comp false t z j₀) (comp true t z b₀) (comp false t z k₀) v (G t z))) ?_ c (i₀+a₀+j₀+b₀+k₀+2) ?_
  · intro x y u v r
    simp only [eight,mul_joint_left,mul_joint_right,tr_joint]
    ring
  intro c₀ _
  rw [show c₀+(i₀+a₀+j₀+b₀+k₀+2) = i₀+a₀+j₀+b₀+k₀+c₀+2 by omega]
  exact sign t z i₀ a₀ j₀ b₀ k₀ c₀


noncomputable section

def returnSix (i a j b k c : ℕ) :=
  mul (regularWord i a j b k) (ones c)

theorem fourBox (n r h : ℕ) (x y : Poly) (radius : 2*h ≤ n)
    (w : ∃ p : Poly, 4*(x-y) = (1-C (X:Polynomial ℤ))^2*(1-(X:Poly)^2)*p ∧
      Pos X (C X) n p) : box r h y ≤ box r h x := by
  obtain ⟨p,hp,pos⟩ := w
  have e := congrArg (box r h) hp
  rw [show (4:Poly)=2*2 by ring,mul_assoc,two_mul,two_mul,box_add,box_add,box_sub,
      gap_coefficient] at e
  have nonneg := coefficient_nonneg pos (2*r) h radius
  omega

theorem returnBox (i a j b k c r h : ℕ) (radius : 2*h ≤ i+a+j+b+k+c+2) :
    box r h (last (returnSix i a j b k c)) ≤
      box r h (between (zeros (i+j+k)) (a+b+c)) := by
  have g := liftThree t z i a j b k c
  simp only [eight,assoc] at g
  apply fourBox _ _ _ _ _ radius
  simp only [between,last,returnSix,regularWord,zeros,ones,rp_add,assoc]
  exact g

/-- Three interior zero blocks with the final return boundary. -/
theorem three_blocks_return (i a j b k c r h : ℕ) (radius : 2*h ≤ i+a+j+b+k+c+2) :
    bal r h (pattern i a j b k ++ List.replicate c false) ≤
      reg r h (List.replicate (i+j+k) true) (a+b+c) := by
  rw [balanced_eq _ _ _ (by simp [pattern];omega),regular_eq _ _ _ _ (by simp;omega)]
  simp only [pattern,mat_append,mat_replicate,flip_mul,flip_rp,
    Bool.not_true,Bool.not_false]
  exact returnBox i a j b k c r h radius

#print axioms three_blocks_return

end
end WangSorting.ThreeReturn
