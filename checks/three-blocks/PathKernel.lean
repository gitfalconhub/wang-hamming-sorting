import Crossing

/-! The path kernel for the five middle lengths a,j,b,k,c in the regular case.
Its constant term is the indicator that ajb, ajc, akc or bkc survives. -/
namespace WangSorting.Crossing
open WangSorting.IntervalCone WangSorting.BalancedSign WangSorting.BlockPolynomials
variable {R : Type*} [CommRing R]

def path (z a j b k c : R) :=
  E z c a j b k + b*j*k*(join z a c-1)

theorem path_centered (t z : R) (a j b k c : ℕ) :
    Centered t z ((a:ℤ)+j+b+k+c-3)
      (path z (geom z a) (geom z j) (geom z b) (geom z k) (geom z c)) := by
  by_cases h : a+c=0
  · obtain ⟨rfl,rfl⟩ : a=0 ∧ c=0 := by omega
    left
    simp [path,E,join,show geom z 0 = 0 by simp [geom]]
  · obtain ⟨d,hd⟩ : ∃ d, a+c=d+1 := ⟨a+c-1,by omega⟩
    rw [path,join_geom,hd,geom_head,add_sub_cancel_left]
    apply Cadd
    · exact adjust (crossing _ _ _ _ _ _ _) (by omega)
    · exact adjust (cmul (cmul (cmul (cg _ _ _) (cg _ _ _)) (cg _ _ _))
        (cmul (cz _ _) (cg _ _ _))) (by omega)

#print axioms path_centered
end WangSorting.Crossing
