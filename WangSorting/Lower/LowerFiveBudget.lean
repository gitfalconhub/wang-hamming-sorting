import Mathlib.Tactic

namespace WangSorting.LowerFiveBudget

theorem boxes {a b c e z s Z Y : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (he : 0 ≤ e) (hz : 0 ≤ z)
    (sum : s=a+b+c+e+z)
    (count : Z ≤ z*(a*b+a*e+c*e)+(a+e)*b*c)
    (projections : Y ≤ 2*(a*b+a*e+c*e)+z*(2*(a+e)+(b+c))+(a+e)*(b+c)+2*b*c) :
    25*Z ≤ s^3 ∧ 4*Y ≤ 3*s^2 := by
  let x := a+e
  let y := b+c
  let v := a-e
  let u := b-c
  have hx : 0 ≤ x := by unfold x; omega
  have hy : 0 ≤ y := by unfold y; omega
  have tot : s=x+y+z := by unfold x y; omega
  have h : 4*Z ≤ z*(x+y)^2+(x-z)*(y^2-u^2)-z*(v-u)^2 := by
    unfold x y v u; linarith
  have proj : 2*Y ≤ s^2+2*x*(s-x)-z^2-(u-v)^2 := by
    rw [sum]; unfold x u v; linarith
  have sz : 0 ≤ s := by omega
  have sq := mul_nonneg (show 0 ≤ z by omega) (sq_nonneg (v-u))
  have pow := pow_nonneg sz 3
  constructor
  · by_cases le : x ≤ z
    · have diff : 0 ≤ y^2-u^2 := by
        unfold y u
        nlinarith [mul_nonneg hb hc]
      have neg := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr le) diff
      have bound := mul_nonneg (sq_nonneg (s-3*z)) (show 0 ≤ 4*s-3*z by omega)
      rw [show x+y=s-z by omega] at h
      linarith only [h,neg,bound,pow,sq]
    · have drop := mul_nonneg (show 0 ≤ x-z by omega) (sq_nonneg u)
      have up : 4*Z ≤ x*((s-x)^2+z*(x-z)) := by
        rw [tot]
        linarith only [h,drop,sq]
      by_cases mid : 3*x ≤ 2*s
      · have top := mul_nonneg hx (sq_nonneg (x-2*z))
        have cert := mul_nonneg (sq_nonneg (5*x-2*s)) (show 0 ≤ 4*s-5*x by omega)
        linarith only [up,top,cert]
      · have top := mul_nonneg (mul_nonneg hx (show 0 ≤ s-x-z by omega))
          (show 0 ≤ x-(s-x)-z by omega)
        have cert := mul_nonneg (sq_nonneg (3*x-2*s)) (show 0 ≤ 3*x+s by omega)
        linarith only [up,top,cert,pow]
  · have zz := sq_nonneg z
    linarith only [proj,zz,sq_nonneg (s-2*x),sq_nonneg (u-v)]

theorem charge {m N Q S U W V D V₁ r η p P C : ℤ}
    (hn : 5 ≤ N) (hv : 0 ≤ V)
    (inc : (N-1)*U+(N-2)*W+(N-3)*V ≤ S)
    (motion : Q ≤ 4*U+4*W+V+4*r+6-η) (one : V₁ ≤ W+2*U+r)
    (grouped : 2*P ≤ (p+1)*p)
    (ledger : C ≤ (N-3)*Q + m*(4*D-2) + 3*U + 2*V₁ + P) :
    2*C ≤ 2*(4*S+4*m*D-2*m-U-2*W+2*r+(N-3)*(4*r+6-η))+(p+1)*p := by
  have high := mul_le_mul_of_nonneg_left motion (show 0 ≤ N-3 by omega)
  have spare := mul_nonneg (show 0 ≤ N-3 by omega) hv
  linarith only [inc,one,grouped,ledger,high,spare]

theorem savings {p N U W r t η : ℤ} (hn : 5 ≤ N)
    (top : t ≤ 2*p) (hu : 0 ≤ U) (hw : 0 ≤ W)
    (cases : (r ≤ t-2 ∧ η=0) ∨
      (r=t ∧ 3 ≤ U ∧ 7 ≤ η ∧
       (N=5 → t=2*p → (9 ≤ η ∨ (p=4 ∧ 5 ≤ U ∧ 8 ≤ η))))) :
    12 ≤ U+2*W+12*p+4*t-10*r+2*N-18+(N-3)*η := by
  rcases cases with ⟨hr,hη⟩|⟨hr,hu',he,rare⟩
  · rw [hη,mul_zero]; omega
  have enough := mul_le_mul_of_nonneg_left he (show 0 ≤ N-3 by omega)
  by_cases eq : N=5
  · by_cases high : t=2*p
    · have := rare eq high
      rw [eq]; norm_num; omega
    · omega
  · omega

theorem cubic (p : ℤ) (hp : 3 ≤ p) :
    -3600 < 100*p*(p-1)*(p+4) - 150*(p+1)*p - 36*(p+1)^3 -225*(p+1)^2 := by
  by_cases lo : p < 5
  · interval_cases p <;> norm_num
  have a := pow_nonneg (show 0 ≤ p-5 by omega) 3
  have b := sq_nonneg (p-5)
  linarith only [a,b,show 5≤p by omega]

theorem finish {p m N G S T U W r t η Z Y C R D : ℤ} (hp : 3 ≤ p)
    (boxesZ : 25*Z ≤ (p+1)^3) (boxesY : 4*Y ≤ 3*(p+1)^2)
    (rank3 : 3*R ≤ p*(p-1)*(p-2)+9*Z+3*Y)
    (cost : 2*C ≤ 2*(4*S+4*m*D-2*m-U-2*W+2*r+(N-3)*(4*r+6-η))+(p+1)*p)
    (triples : (p+1)*p*(p-1)+6*(S+3*p+t+1+(N-5)*(r+2)) ≤ 6*T)
    (reserve : 12 ≤ U+2*W+12*p+4*t-10*r+2*N-18+(N-3)*η)
    (gain : 4*T+4*m*D-C-R ≤ G) :
    2*m+1 ≤ G := by
  have h : 2*m < G := by
    linarith only [boxesZ,boxesY,rank3,cost,triples,reserve,gain,cubic p hp]
  omega

end WangSorting.LowerFiveBudget
