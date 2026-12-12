import Mathlib.Tactic

namespace WangSorting.OrderedEdgeBudget

def trip (n : ℤ) := n*(n-1)*(n-2)

/-- Exact grouped correction when all extra sites are ones. -/
theorem grouped_one (M N p : ℤ) :
    M*(M+2)-(M+p-1)*(M+p-1+4-(p+N)) =
    M*(N-p)+(p-1)*(N-3) := by ring

theorem ones_margin {q T U R Z F G : ℤ} (hq : 5 ≤ q)
    (trips : 6*T=trip (q+2))
    (low : 4*T-3*U-R+F ≤ G)
    (rank : 3*R ≤ trip (q+1)+9*Z+6*U)
    (estimate : 2*(3*Z-F+5*U) ≤ 11*q^2-75*q+164) :
    68 ≤ G := by
  have a := pow_nonneg (show 0 ≤ q-5 by omega) 3
  have b := sq_nonneg (q-5)
  unfold trip at *
  linarith

theorem two_cost {N m C Q U W V a S P delta J D e : ℤ}
    (large : 6 ≤ N) (V0 : 0 ≤ V)
    (incidence : N*U+(N-1)*W+(N-2)*V ≤ S)
    (trips : (4*a+e)*(N-1)+3*e+40 ≤ 4*P)
    (motion : Q ≤ 4*U+4*W+V+4*a+e)
    (mark : m*Q ≤ 4*m*delta+W+3*e)
    (first : J ≤ W+2*U+a)
    (fee : C ≤ (N-1+m)*Q+2*J+3*U+D) :
    C ≤ 4*S+4*P+4*m*delta+3*U+3*W+2*a+D-40 := by
  have bound := mul_le_mul_of_nonneg_left motion (show 0 ≤ N-1 by omega)
  have slack := mul_nonneg (show 0 ≤ 3*N-7 by omega) V0
  linarith

/-- The collision penalty when the two terminal cuts can use a single
nonunit zero-run fits in the square terms of the spacing estimate. -/
theorem two_numeric {a b c h p L : ℤ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 0 ≤ c) (hh : 4 ≤ h)
    (hp : p=a+b+c+h)
    (penalty : L ≤ (h-4)^2+(h-4)+c^2-c) :
    3*49 < trip p-3*(2*a+2*a*b+8*b*(a-1)+3*b*(b-1)+4*b*c+
        10*b*h-16*b+3*a*b*c+c*(a+b)-40+L) := by
  obtain ⟨x,hx⟩ := Int.le.dest ha
  obtain ⟨y,hy⟩ := Int.le.dest hb
  obtain ⟨z,hz⟩ := Int.le.dest hh
  subst p a b h
  have cub : 0 ≤ ((x:ℤ)+y+c+z)^3-9*x*y*c := by
    have h : 0 ≤ (x:ℤ)+y+c := by omega
    have diff := pow_le_pow_left₀ h (show (x:ℤ)+y+c ≤ (x:ℤ)+y+c+z by omega) 3
    have aux := mul_nonneg (sq_nonneg ((x:ℤ)+y-2*c)) (show 0 ≤ 4*((x:ℤ)+y)+c by omega)
    have a1 := mul_nonneg hc (sq_nonneg ((x:ℤ)-y))
    have a2 : 0 ≤ (x:ℤ)*y*c := by positivity
    linarith
  have sq : 0 < 6*(y:ℤ)^2-13*y+9 := by nlinarith [sq_nonneg (12*(y:ℤ)-13)]
  have xc : 0 ≤ (x:ℤ)*c := by positivity
  have yc : 0 ≤ (y:ℤ)*c := by positivity
  have zc : 0 ≤ (z:ℤ)*c := by positivity
  have xz : 0 ≤ (x:ℤ)*z := by positivity
  have x0 : 0 ≤ (x:ℤ) := by omega
  have z0 : 0 ≤ (z:ℤ) := by omega
  unfold trip
  linarith [sq_nonneg (x:ℤ),sq_nonneg (z:ℤ),sq_nonneg c]

theorem two_margin {a b c h p L U W D T S P m delta C R Z H F B G : ℤ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 0 ≤ c) (hh : 4 ≤ h)
    (hp : p=a+b+c+h)
    (penalty : L ≤ (h-4)^2+(h-4)+c^2-c)
    (pairs : 2*D=p*(p-1)) (aligned : U+W ≤ D)
    (triples : 6*T=trip (p+1)+6*(S+P))
    (two : C ≤ 4*S+4*P+4*m*delta+3*U+3*W+2*a+D-40)
    (three : 3*R ≤ trip p+9*Z+6*a*b+3*H)
    (four : B-L ≤ F)
    (cuts : 3*Z+H-B ≤ 8*b*(a-1)+3*b*(b-1)+4*b*c+10*b*h-16*b+3*a*b*c+c*(a+b))
    (bound : 4*T+4*m*delta-C-R+F ≤ G) :
    49 ≤ G := by
  have n := two_numeric ha hb hc hh hp penalty
  unfold trip at *
  linarith

end WangSorting.OrderedEdgeBudget
