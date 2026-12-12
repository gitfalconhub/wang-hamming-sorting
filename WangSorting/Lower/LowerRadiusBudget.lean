import Mathlib.Tactic

namespace WangSorting.LowerRadiusBudget

def cost (m M Q U X₁ X₂ : ℤ) : ℤ :=
  if m = 0 then M*Q+2*U
  else M*(Q+U-X₁-X₂-(if m=1 then 0 else X₂))+2*(U-X₂)

theorem window_bound {N m Q U W A D S X₁ X₂ : ℤ}
    (large : 5 ≤ N) (low : 0 ≤ m)
    (nonneg : 0 ≤ A) (bound : A ≤ U) (pos : 0 ≤ W) (deep : A ≤ X₂)
    (recover : U ≤ X₁ + X₂)
    (fixedSite : Q ≤ 4*D+4*A+W-2)
    (incidences : (N-3)*Q ≤ 4*S-4*U+(9-3*N)*W+6*(N-3))
    (motion : Q+U-X₁-2*X₂ ≤ 4*D-2) :
    cost m (N-3+m) Q U X₁ X₂ ≤ 4*S+6*(N-3)+m*(4*D-2) := by
  have w5 := mul_nonneg (sub_nonneg.mpr large) pos
  by_cases zero : m = 0
  · subst m; norm_num [cost]; linarith
  by_cases one : m = 1
  · have recov := mul_nonneg (show 0 ≤ N-2 by omega) (sub_nonneg.mpr recover)
    subst m; norm_num [cost]; linarith
  have recov := mul_nonneg (show 0 ≤ N-3 by omega) (show 0 ≤ X₁+2*X₂-U by omega)
  have slope := mul_le_mul_of_nonneg_left motion low
  simp only [cost,if_neg zero,if_neg one]
  linarith

def threeCost (m X₂ X₃ Y₂ Y₃ : ℤ) : ℤ :=
  if m = 0 then Y₂+Y₃
  else Y₂+2*Y₃-X₂-X₃-(if m=1 then 0 else X₃)

theorem three_bound {m X₂ X₃ Y₂ Y₃ p Z Y : ℤ}
    (nonneg : 0 ≤ X₃) (contract : Y₃ ≤ X₂+X₃)
    (moved : 3*(Y₂+Y₃) ≤ p*(p-1)*(p-2)+9*Z+3*Y) :
    3*threeCost m X₂ X₃ Y₂ Y₃ ≤ p*(p-1)*(p-2)+9*Z+3*Y := by
  unfold threeCost
  split_ifs <;> linarith

theorem boxes {a b c e z s Z Y : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (he : 0 ≤ e) (hz : 2 ≤ z)
    (sum : s=a+b+c+e+z)
    (count : Z ≤ z*(a*b+a*e+c*e)+(a+e)*b*c)
    (projections : Y ≤ 2*(a*b+a*e+c*e)+z*(2*(a+e)+(b+c))+(a+e)*(b+c)+2*b*c) :
    25*Z ≤ s^3 ∧ 4*Y ≤ 3*s^2-8 := by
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
  · have zz : 4 ≤ z^2 := by nlinarith
    linarith only [proj,zz,sq_nonneg (s-2*x),sq_nonneg (u-v)]

theorem finish {p N Z Y S T D m R C G : ℤ}
    (hp : 4 ≤ p)
    (cub : 25*Z ≤ (p+2)^3) (square : 4*Y ≤ 3*(p+2)^2-8)
    (triples : 6*T ≥ (p+1)*p*(p-1)+6*(S+p+2*N-4))
    (rank3 : 3*R ≤ p*(p-1)*(p-2)+9*Z+3*Y)
    (rank2 : C ≤ 4*S+6*(N-3)+m*(4*D-2))
    (ledger : 4*T+4*m*D-R-C ≤ G) :
    2*(N-3+m)+7 ≤ G := by
  have bound : p*(p-1)*(p+1)+3*p*(p-1)+12*p+6*N+6-9*Z-3*Y ≤ 3*(G-2*m) := by
    linarith only [triples,rank3,rank2,ledger]
  by_cases low : p ≤ 5
  · interval_cases p <;> norm_num at cub square bound ⊢ <;> omega
  have a := pow_nonneg (show 0 ≤ p-6 by omega) 3
  have b := sq_nonneg (p-6)
  linarith only [bound,cub,square,a,b,show 6 ≤ p by omega]

end WangSorting.LowerRadiusBudget
