import BalancedSign

/-! Crossing term for a four-slot inversion. When s is positive, its
constant coefficient detects the union aj, ak, bk without overcounting. -/
namespace WangSorting.Crossing
open WangSorting.BlockPolynomials WangSorting.IntervalCone WangSorting.BalancedSign
variable {R : Type*} [CommRing R]

def E (z s a j b k : R) : R :=
  s * join z a b * join z j k + b*j*(join z a k - s)

theorem alt (z a j b k d : R) :
    E z (join z a d) a j b k =
    a * join z (join z a d) b * join z j k +
      (1+(z-1)*a)*b*k*join z d j := by
  simp only [E,join]
  ring

theorem adjust {t z x : R} {i j : ℤ} (h : Centered t z i x) (e : i=j) :
    Centered t z j x := e ▸ h

theorem Cadd {t z p q : R} {m : ℤ}
    (h : Centered t z m p) (g : Centered t z m q) :
    Centered t z m (p+q) := by
  rcases h with ha | ⟨a,he,hp⟩
  · rwa [ha,zero_add]
  rcases g with hb | ⟨b,hf,hq⟩
  · rw [hb,add_zero]
    exact Or.inr ⟨a,he,hp⟩
  obtain rfl : a=b := by omega
  exact Or.inr ⟨a,he,Pos.add hp hq⟩

theorem cpow (t z : R) (m : ℕ) : Centered t z (2*(m:ℤ)) (z^m) := by
  induction m with
  | zero => simpa using c_one t z
  | succ m ih =>
    rw [pow_succ]
    exact adjust (cmul ih (cz t z)) (by omega)

theorem crossing (t z : R) (s a j b k : ℕ) :
    Centered t z ((s:ℤ)+a+j+b+k-3)
      (E z (geom z s) (geom z a) (geom z j) (geom z b) (geom z k)) := by
  by_cases h : a ≤ s
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [← join_geom z a d,alt]
    simp only [join_geom,geom_tail]
    apply Cadd
    · exact adjust (cmul (cmul (cg _ _ _) (cg _ _ _)) (cg _ _ _)) (by omega)
    · exact adjust (cmul (cmul (cmul (cpow _ _ _) (cg _ _ _))
        (cg _ _ _)) (cg _ _ _)) (by omega)
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show s ≤ a+k by omega)
    rw [E,join_geom,join_geom,join_geom,hd,geom_join z s d,add_sub_cancel_left]
    apply Cadd
    · exact adjust (cmul (cmul (cg _ _ _) (cg _ _ _)) (cg _ _ _)) (by omega)
    · exact adjust (cmul (cmul (cg _ _ _) (cg _ _ _)) (cmul (cpow _ _ _) (cg _ _ _))) (by omega)

end WangSorting.Crossing
