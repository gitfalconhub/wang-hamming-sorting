import BalancedSign
namespace WangSorting.RegularSign
open WangSorting.BlockPolynomials WangSorting.IntervalCone WangSorting.BalancedSign
variable {R : Type*} [CommRing R]
set_option maxHeartbeats 2400000

theorem pos0 (t z : R) (i a j b k s : ℕ) :
    Pos t z (i+a+j+b+k+s+2)
      (C0 z (geom z i) (geom z a) (geom z j) (geom z b) (geom z k) (geom z s)) := by
  have z2 : 1+z = geom z 2 := c2_geom z
  simp only [C0,z2,c2_geom,join_geom,pow_two]
  exact cpos (cmul (cmul (cmul (cg t z (2)) (cg t z (2))) (cg t z (a+b))) (cg t z (i+j+(k+s)+2))) (by omega)

theorem posside (t z : R) (i a j b k s : ℕ) :
    Pos t z (i+a+j+b+k+s+2)
      (side z (geom z i) (geom z a) (geom z j) (geom z b) (geom z k) (geom z s)) := by
  simp only [side,c2_geom,c3_geom,c4_geom,c6_geom,inc_geom,join_geom,
    show z^3 = z*z*z by ring,pow_two]
  repeat' apply Pos.add
  · exact cpos (cmul (cmul (cmul (cmul (cmul (cmul (cz t z) (cz t z)) (cg t z (i))) (cg t z (a+b))) (cg t z (j+k+1))) (cg t z (s))) (cg t z (2))) (by omega)
  · exact cpos (cmul (cmul (cmul (cmul (cmul (c_two t z) (cmul (cmul (cz t z) (cz t z)) (cz t z))) (cg t z (a))) (cg t z (j))) (cg t z (i+b))) (cg t z (k+s))) (by omega)
  · exact cpos (cmul (cmul (cmul (cmul (cmul (cz t z) (cg t z (i+1))) (cg t z (a+b))) (cg t z (j+k+2))) (cg t z (s))) (cg t z (2))) (by omega)
  · exact cpos (cmul (cmul (cmul (cmul (cmul (cmul (c_two t z) (cz t z)) (cg t z (a))) (cg t z (j))) (cg t z (b))) (cg t z (i+(k+s)+2))) (cg t z (3))) (by omega)
  · exact cpos (cmul (cmul (cmul (cmul (cmul (cz t z) (cz t z)) (cg t z (a))) (cg t z (j))) (cg t z (b))) (cg t z (i+(k+s)+2))) (by omega)
  · exact cpos (cmul (cmul (cmul (cmul (cmul (cmul (c_two t z) (cz t z)) (cg t z (i))) (cg t z (j))) (cg t z (b))) (cg t z (a+(k+s)+3))) (cg t z (2))) (by omega)
  · exact cpos (cmul (cmul (cmul (cmul (cmul (c_two t z) (cmul (cz t z) (cz t z))) (cg t z (a))) (cg t z (j))) (cg t z (i+b+2))) (cg t z (k+s))) (by omega)
  · exact cpos (cmul (cmul (cmul (cg t z (a)) (cg t z (j))) (cg t z (b))) (cg t z (i+(k+s)+6))) (by omega)
  · exact cpos (cmul (cmul (cmul (cmul (cmul (cz t z) (cg t z (a))) (cg t z (j))) (cg t z (b))) (cg t z (i+(k+s)+1))) (cg t z (4))) (by omega)

theorem split2 (z i a j b k s : R) :
    C2 z i a j b k s =
      c2 z*c2 z*j*z^2*inc z (join z i b)*a*k*s +
      c2 z*c2 z*j*z^2*inc z (join z a k)*i*b*s +
      c2 z*c2 z*j*z^2*a*b*inc z s*inc z i*k +
      c2 z*c2 z*j*z^2*a*b*inc z s*inc z k*i +
      c2 z*c4 z*j*z*inc z i*inc z k*a*b*s := by
  unfold C2 c2 c4
  grind

theorem pos2 (t z : R) (i a j b k s : ℕ) :
    Pos t z (i+a+j+b+k+s+2)
      (C2 z (geom z i) (geom z a) (geom z j) (geom z b) (geom z k) (geom z s)) := by
  simp only [split2,c2_geom,c4_geom,inc_geom,join_geom,pow_two]
  repeat' apply Pos.add
  · exact cpos (cmul (cmul (cmul (cmul (cmul (cmul (cmul (cg t z (2)) (cg t z (2))) (cg t z (j))) (cmul (cz t z) (cz t z))) (cg t z (i+b+1))) (cg t z (a))) (cg t z (k))) (cg t z (s))) (by omega)
  · exact cpos (cmul (cmul (cmul (cmul (cmul (cmul (cmul (cg t z (2)) (cg t z (2))) (cg t z (j))) (cmul (cz t z) (cz t z))) (cg t z (a+k+1))) (cg t z (i))) (cg t z (b))) (cg t z (s))) (by omega)
  · exact cpos (cmul (cmul (cmul (cmul (cmul (cmul (cmul (cmul (cg t z (2)) (cg t z (2))) (cg t z (j))) (cmul (cz t z) (cz t z))) (cg t z (a))) (cg t z (b))) (cg t z (s+1))) (cg t z (i+1))) (cg t z (k))) (by omega)
  · exact cpos (cmul (cmul (cmul (cmul (cmul (cmul (cmul (cmul (cg t z (2)) (cg t z (2))) (cg t z (j))) (cmul (cz t z) (cz t z))) (cg t z (a))) (cg t z (b))) (cg t z (s+1))) (cg t z (k+1))) (cg t z (i))) (by omega)
  · exact cpos (cmul (cmul (cmul (cmul (cmul (cmul (cmul (cmul (cg t z (2)) (cg t z (4))) (cg t z (j))) (cz t z)) (cg t z (i+1))) (cg t z (k+1))) (cg t z (a))) (cg t z (b))) (cg t z (s))) (by omega)

theorem twice (t z : R) (n : ℕ) (p : R) (h : Pos t z n p) :
    Pos t z n (2*p) := by
  rw [two_mul]
  exact h.add h

theorem tstep (t z : R) (n : ℕ) (p : R) (h : Pos t z n p) (e : ℕ) :
    Pos t z n (t^e*p) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ',mul_assoc]
    simpa only [zero_add] using Pos.tee.mul ih

theorem regular_sign (t z : R) (i a j b k s : ℕ) :
    ∃ p : R,
      2*regularGap t z (geom z i) (geom z a) (geom z j) (geom z b) (geom z k) (geom z s) =
        (1-z)^2*(1-t^2)*p ∧ Pos t z (i+a+j+b+k+s+2) p := by
  rw [regular]
  refine ⟨_,rfl,Pos.add (Pos.add (twice _ _ _ _ (pos0 t z i a j b k s)) ?_) ?_⟩
  · apply tstep
    apply Pos.add
    · exact posside t z i a j b k s
    · rw [show i+a+j+b+k+s+2 = k+b+j+a+i+s+2 by omega]
      exact posside t z k b j a i s
  · rw [mul_assoc]
    exact twice _ _ _ _ (tstep t z _ _ (pos2 t z i a j b k s) 4)

end WangSorting.RegularSign
