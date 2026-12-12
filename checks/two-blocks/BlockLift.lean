import RegularSign
import RunLift
namespace WangSorting.BlockLift

open WangSorting WangSorting.IntervalCone WangSorting.RunLift WangSorting.BlockPolynomials
variable {R : Type*} [CommRing R]
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem balanced_lift (t z : R) (i a j b : ℕ) :
    ∃ p : R, (six (F t z) (rp false t z i) (rp false t z j) (F t z) (rp false t z a) (rp false t z b) -
        six (F t z) (rp false t z i) (rp true t z a) (rp false t z j) (rp true t z b) (G t z)) =
        (1-z)^2*(1-t^2)*p ∧ Pos t z (i+a+j+b+2) p := by
  rw [show i+a+j+b+2 = i+(a+j+b+2) by omega]
  refine lift_run t z false (fun u v =>
        (six (F t z) u (rp false t z j) (F t z) (rp false t z a) (rp false t z b) -
        six (F t z) v (rp true t z a) (rp false t z j) (rp true t z b) (G t z))) ?_ i (a+j+b+2) ?_
  · intro x y u v r
    simp only [six,mul_joint_left,mul_joint_right,tr_joint]
    ring
  intro i₀ _
  rw [show i₀+(a+j+b+2) = a+(i₀+j+b+2) by omega]
  refine lift_run t z true (fun u v =>
        (six (F t z) (comp false t z i₀) (rp false t z j) (F t z) u (rp false t z b) -
        six (F t z) (comp false t z i₀) v (rp false t z j) (rp true t z b) (G t z))) ?_ a (i₀+j+b+2) ?_
  · intro x y u v r
    simp only [six,mul_joint_left,mul_joint_right,tr_joint]
    ring
  intro a₀ _
  rw [show a₀+(i₀+j+b+2) = j+(i₀+a₀+b+2) by omega]
  refine lift_run t z false (fun u v =>
        (six (F t z) (comp false t z i₀) u (F t z) (comp false t z a₀) (rp false t z b) -
        six (F t z) (comp false t z i₀) (comp true t z a₀) v (rp true t z b) (G t z))) ?_ j (i₀+a₀+b+2) ?_
  · intro x y u v r
    simp only [six,mul_joint_left,mul_joint_right,tr_joint]
    ring
  intro j₀ _
  rw [show j₀+(i₀+a₀+b+2) = b+(i₀+a₀+j₀+2) by omega]
  refine lift_run t z true (fun u v =>
        (six (F t z) (comp false t z i₀) (comp false t z j₀) (F t z) (comp false t z a₀) u -
        six (F t z) (comp false t z i₀) (comp true t z a₀) (comp false t z j₀) v (G t z))) ?_ b (i₀+a₀+j₀+2) ?_
  · intro x y u v r
    simp only [six,mul_joint_left,mul_joint_right,tr_joint]
    ring
  intro b₀ _
  rw [show b₀+(i₀+a₀+j₀+2) = i₀+a₀+j₀+b₀+2 by omega]
  exact BalancedSign.balanced_sign t z i₀ a₀ j₀ b₀

theorem regular_lift (t z : R) (i a j b k s : ℕ) :
    ∃ p : R, 2*(eight (F t z) (rp false t z i) (rp false t z j) (rp false t z k) (F t z) (rp false t z a) (rp false t z b) (rp false t z s) -
        eight (F t z) (rp false t z i) (rp true t z a) (rp false t z j) (rp true t z b) (rp false t z k) (F t z) (rp false t z s)) =
        (1-z)^2*(1-t^2)*p ∧ Pos t z (i+a+j+b+k+s+2) p := by
  rw [show i+a+j+b+k+s+2 = i+(a+j+b+k+s+2) by omega]
  refine lift_run t z false (fun u v =>
        2*(eight (F t z) u (rp false t z j) (rp false t z k) (F t z) (rp false t z a) (rp false t z b) (rp false t z s) -
        eight (F t z) v (rp true t z a) (rp false t z j) (rp true t z b) (rp false t z k) (F t z) (rp false t z s))) ?_ i (a+j+b+k+s+2) ?_
  · intro x y u v r
    simp only [eight,mul_joint_left,mul_joint_right,tr_joint]
    ring
  intro i₀ _
  rw [show i₀+(a+j+b+k+s+2) = a+(i₀+j+b+k+s+2) by omega]
  refine lift_run t z true (fun u v =>
        2*(eight (F t z) (comp false t z i₀) (rp false t z j) (rp false t z k) (F t z) u (rp false t z b) (rp false t z s) -
        eight (F t z) (comp false t z i₀) v (rp false t z j) (rp true t z b) (rp false t z k) (F t z) (rp false t z s))) ?_ a (i₀+j+b+k+s+2) ?_
  · intro x y u v r
    simp only [eight,mul_joint_left,mul_joint_right,tr_joint]
    ring
  intro a₀ _
  rw [show a₀+(i₀+j+b+k+s+2) = j+(i₀+a₀+b+k+s+2) by omega]
  refine lift_run t z false (fun u v =>
        2*(eight (F t z) (comp false t z i₀) u (rp false t z k) (F t z) (comp false t z a₀) (rp false t z b) (rp false t z s) -
        eight (F t z) (comp false t z i₀) (comp true t z a₀) v (rp true t z b) (rp false t z k) (F t z) (rp false t z s))) ?_ j (i₀+a₀+b+k+s+2) ?_
  · intro x y u v r
    simp only [eight,mul_joint_left,mul_joint_right,tr_joint]
    ring
  intro j₀ _
  rw [show j₀+(i₀+a₀+b+k+s+2) = b+(i₀+a₀+j₀+k+s+2) by omega]
  refine lift_run t z true (fun u v =>
        2*(eight (F t z) (comp false t z i₀) (comp false t z j₀) (rp false t z k) (F t z) (comp false t z a₀) u (rp false t z s) -
        eight (F t z) (comp false t z i₀) (comp true t z a₀) (comp false t z j₀) v (rp false t z k) (F t z) (rp false t z s))) ?_ b (i₀+a₀+j₀+k+s+2) ?_
  · intro x y u v r
    simp only [eight,mul_joint_left,mul_joint_right,tr_joint]
    ring
  intro b₀ _
  rw [show b₀+(i₀+a₀+j₀+k+s+2) = k+(i₀+a₀+j₀+b₀+s+2) by omega]
  refine lift_run t z false (fun u v =>
        2*(eight (F t z) (comp false t z i₀) (comp false t z j₀) u (F t z) (comp false t z a₀) (comp false t z b₀) (rp false t z s) -
        eight (F t z) (comp false t z i₀) (comp true t z a₀) (comp false t z j₀) (comp true t z b₀) v (F t z) (rp false t z s))) ?_ k (i₀+a₀+j₀+b₀+s+2) ?_
  · intro x y u v r
    simp only [eight,mul_joint_left,mul_joint_right,tr_joint]
    ring
  intro k₀ _
  rw [show k₀+(i₀+a₀+j₀+b₀+s+2) = s+(i₀+a₀+j₀+b₀+k₀+2) by omega]
  refine lift_run t z false (fun u v =>
        2*(eight (F t z) (comp false t z i₀) (comp false t z j₀) (comp false t z k₀) (F t z) (comp false t z a₀) (comp false t z b₀) u -
        eight (F t z) (comp false t z i₀) (comp true t z a₀) (comp false t z j₀) (comp true t z b₀) (comp false t z k₀) (F t z) v)) ?_ s (i₀+a₀+j₀+b₀+k₀+2) ?_
  · intro x y u v r
    simp only [eight,mul_joint_right,tr_joint]
    ring
  intro s₀ _
  rw [show s₀+(i₀+a₀+j₀+b₀+k₀+2) = i₀+a₀+j₀+b₀+k₀+s₀+2 by omega]
  exact RegularSign.regular_sign t z i₀ a₀ j₀ b₀ k₀ s₀

end WangSorting.BlockLift
