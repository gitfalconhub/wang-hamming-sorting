import PathKernel

/-! A centered six-slot crossing. It interpolates the five-slot path
without requiring multiplication of that entire path by the tail. -/
namespace WangSorting.Crossing
open WangSorting.BlockPolynomials WangSorting.IntervalCone WangSorting.BalancedSign
variable {R : Type*} [CommRing R]

def tailE (z d a j b k c : R) :=
  d*E z c a j b k + b*j*k*(join z a c-d)

theorem tail_alt (z d a j b k c : R) :
    tailE z d a j b k c =
    a*c*join z j k*join z d b +
    a*b*j*(join z d k-c) + b*k*c*(join z d j-a) := by
  simp only [tailE,E,join]
  ring

theorem diff (z : R) (u v : ℕ) (h : u ≤ v) :
    geom z v - geom z u = z^u * geom z (v-u) := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [geom_join,add_sub_cancel_left,Nat.add_sub_cancel_left]

theorem tail_pos (t z : R) (d a j b k c : ℕ) :
    Centered t z ((d:ℤ)+a+j+b+k+c-4)
      (tailE z (geom z d) (geom z a) (geom z j) (geom z b) (geom z k) (geom z c)) := by
  by_cases h : d ≤ a+c
  · rw [tailE,join_geom,diff z d _ h]
    apply Cadd
    · exact adjust (cmul (cg _ _ _) (crossing _ _ _ _ _ _ _)) (by omega)
    · exact adjust (cmul (cmul (cmul (cg _ _ _) (cg _ _ _)) (cg _ _ _))
        (cmul (cpow _ _ _) (cg _ _ _))) (by omega)
  · rw [tail_alt,join_geom,join_geom,join_geom,join_geom,
      diff z c (d+k) (by omega),diff z a (d+j) (by omega)]
    apply Cadd
    · apply Cadd
      · exact adjust (cmul (cmul (cmul (cg _ _ _) (cg _ _ _)) (cg _ _ _))
          (cg _ _ _)) (by omega)
      · exact adjust (cmul (cmul (cmul (cg _ _ _) (cg _ _ _)) (cg _ _ _))
          (cmul (cpow _ _ _) (cg _ _ _))) (by omega)
    · exact adjust (cmul (cmul (cmul (cg _ _ _) (cg _ _ _)) (cg _ _ _))
        (cmul (cpow _ _ _) (cg _ _ _))) (by omega)

#print axioms tail_pos

end WangSorting.Crossing
