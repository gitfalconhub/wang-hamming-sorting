import BlockPolynomials

/-! The top two grades after reversing the change variable. Work modulo w³,
where w = 1/t, multiplying each input matrix by w. Only diagonal entries
acquire w. The three fields keep the exact terms of degrees zero, one, two. -/
namespace WangSorting.ThreeGrades
open WangSorting.BlockPolynomials

set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
variable {R : Type*} [CommRing R]

structure Jet (R : Type*) where
  hi : R
  mid : R
  lo : R

def add (x y : Jet R) : Jet R :=
  ⟨x.hi+y.hi, x.mid+y.mid, x.lo+y.lo⟩
def times (x y : Jet R) : Jet R :=
  ⟨x.hi*y.hi, x.hi*y.mid+x.mid*y.hi, x.hi*y.lo+x.mid*y.mid+x.lo*y.hi⟩
def rev (m : M R) : M (Jet R) :=
  ⟨⟨0,m.p,0⟩, ⟨m.q,0,0⟩, ⟨m.r,0,0⟩, ⟨0,m.s,0⟩⟩
def mat (x y : M (Jet R)) : M (Jet R) :=
  ⟨add (times x.p y.p) (times x.q y.r), add (times x.p y.q) (times x.q y.s),
   add (times x.r y.p) (times x.s y.r), add (times x.r y.q) (times x.s y.s)⟩
def diag (x : M (Jet R)) := add x.p x.s
def quart (a b c d : M R) := mat (mat (rev a) (rev b)) (mat (rev c) (rev d))
def tr8 (a b c d e f g h : M R) :=
  diag (mat (quart a b c d) (quart e f g h))
def tr10 (a b c d e f g h i j : M R) :=
  diag (mat (mat (quart a b c d) (mat (rev e) (rev f))) (quart g h i j))

def bAct (z i a j b k c : R) :=
  tr8 (F 1 z) (A 1 z i) (B 1 z a) (A 1 z j) (B 1 z b) (A 1 z k) (B 1 z c) (G 1 z)
def bGrp (z i a j b k c : R) :=
  tr8 (F 1 z) (A 1 z i) (A 1 z j) (A 1 z k) (F 1 z) (A 1 z a) (A 1 z b) (A 1 z c)
def two (z x : R) := inc z (inc z x)
def b2 (z i a j b k c : R) :=
  z^2*i*a*two z j*b*k*inc z c*c2 z +
  z*i*inc z a*j*b*k*two z c*c4 z +
  inc z (two z i)*a*j*b*k*inc z c*c5 z +
  z*i*a*j*b*k*inc z (two z c)*c4 z +
  z^2*i*inc z a*j*b*two z k*c*c2 z +
  z*inc z i*a*j*b*two z k*c*c4 z +
  z^2*inc z i*a*j*inc z b*k*c*c3 z +
  z^2*i*two z a*j*b*k*c*c3 z +
  z^2*inc z i*a*j*b*k*c*c4 z +
  z^2*i*a*j*b*k*c*c5 z +
  z^3*a*j*inc z (join z i b)*k*c +
  z^3*a*j*b*k*inc z (join z i c)

theorem balancedHigh (z i a j b k c : R) :
    (bAct z i a j b k c).hi = (bGrp z i a j b k c).hi ∧
    (bAct z i a j b k c).lo - (bGrp z i a j b k c).lo =
      (1-z)^2 * b2 z i a j b k c := by
  simp only [bAct,bGrp,tr8,quart,diag,mat,rev,add,times,A,B,F,G,
    b2,two,c2,c3,c4,c5,inc,join,zero_mul,mul_zero,zero_add,add_zero,one_mul]
  constructor <;> ring

def rAct (z i a j b k c l s : R) :=
  tr10 (F 1 z) (A 1 z i) (B 1 z a) (A 1 z j) (B 1 z b) (A 1 z k)
    (B 1 z c) (A 1 z l) (F 1 z) (A 1 z s)
def rGrp (z i a j b k c l s : R) :=
  tr10 (F 1 z) (A 1 z i) (A 1 z j) (A 1 z k) (A 1 z l) (F 1 z)
    (A 1 z a) (A 1 z b) (A 1 z c) (A 1 z s)
def r4 (z i a j b k c l s : R) := z^4*c2 z^2*i*a*j*b*k*c*l*s
def r3 (z i a j b k c l s : R) :=
  z^2*c2 z^2*c3 z^2*i*a*j*b*k*c*l*s +
  z^3*c2 z^2*(
    inc z (join z i k)*a*j*b*c*l*s +
    inc z (join z a c)*i*j*b*k*l*s +
    inc z (join z j l)*i*a*b*k*c*s +
    inc z (join z a s)*i*j*b*k*c*l +
    inc z (join z c s)*i*a*j*b*k*l) +
  z^2*c2 z^2*(1+z^2)^1*(
    inc z (join z i c)*a*j*b*k*l*s +
    inc z (join z a l)*i*j*b*k*c*s +
    inc z (join z i s)*a*j*b*k*c*l +
    inc z (join z l s)*i*a*j*b*k*c) +
  z^1*c2 z^2*(1+z^2)^2*(
    inc z (join z i l)*a*j*b*k*c*s)

theorem regularHigh (z i a j b k c l s : R) :
    let X := rAct z i a j b k c l s
    let Y := rGrp z i a j b k c l s
    X.hi - Y.hi = (1-z)^2 * r4 z i a j b k c l s ∧
    X.hi - Y.hi + (X.lo - Y.lo) = (1-z)^2 * r3 z i a j b k c l s := by
  simp only [rAct,rGrp,tr10,quart,diag,mat,rev,add,times,A,B,F,
    r4,r3,c2,c3,inc,join,zero_mul,mul_zero,zero_add,add_zero,one_mul]
  constructor <;> ring

#print axioms balancedHigh
#print axioms regularHigh
end WangSorting.ThreeGrades
