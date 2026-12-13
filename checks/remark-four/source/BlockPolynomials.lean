import Mathlib.Tactic

/-! Identities for the two separated blocks after extracting run denominators.
The variables i,a,j,b,k,s denote geometric sums, not run lengths. -/
namespace WangSorting.BlockPolynomials
set_option maxHeartbeats 9000000
set_option maxRecDepth 4000
variable {R : Type*} [CommRing R]

structure M (R : Type*) where
  p : R
  q : R
  r : R
  s : R

def mul (x y : M R) : M R :=
  ⟨x.p*y.p+x.q*y.r,x.p*y.q+x.q*y.s,x.r*y.p+x.s*y.r,x.r*y.q+x.s*y.s⟩
def tr (x : M R) := x.p+x.s
def A (t z x : R) : M R := ⟨1,t*z*x,t*x,1+(z-1)*x⟩
def B (t z x : R) : M R := ⟨1+(z-1)*x,t*x,t*z*x,1⟩
def F (t z : R) : M R := ⟨1+z,t*z^2,t,z*(1+z)⟩
def G (t z : R) : M R := ⟨z*(1+z),t,t*z^2,1+z⟩
def join (z x y : R) := x + (1+(z-1)*x)*y
def inc (z x : R) := 1+z*x
def c2 (z : R) := 1+z
def c3 (z : R) := 1+z+z^2
def c4 (z : R) := 1+z+z^2+z^3
def c5 (z : R) := 1+z+z^2+z^3+z^4
def c6 (z : R) := 1+z+z^2+z^3+z^4+z^5

def six (a b c d e f : M R) :=
  tr (mul (mul (mul a b) c) (mul d (mul e f)))
def eight (a b c d e f g h : M R) :=
  tr (mul (mul (mul a b) (mul c d)) (mul (mul e f) (mul g h)))

def balancedGap (t z i a j b : R) :=
  six (F t z) (A t z i) (A t z j) (F t z) (A t z a) (A t z b) -
  six (F t z) (A t z i) (B t z a) (A t z j) (B t z b) (G t z)

def bal0 (z i a j b : R) :=
  (1+z)^2*inc z (join z i j)*inc z (join z a b)
def bal1 (z i a j b : R) :=
  z*join z i a*j*inc z b*c3 z +
  z^2*i*inc z a*j*inc z b +
  inc z i*a*j*inc z b*c5 z +
  z*i*a*j*join z b (c2 z)*c3 z +
  z*inc z i*a*join z j (c2 z)*b*c2 z +
  z^2*inc z i*a*j*b*c2 z +
  z^2*i*a*j*b*c3 z

theorem balanced (t z i a j b : R) :
    balancedGap t z i a j b =
      (1-z)^2*(1-t^2)*(bal0 z i a j b + t^2*bal1 z i a j b) := by
  simp only [balancedGap,six,tr,mul,A,B,F,G,bal0,bal1,c2,c3,c5,inc,join]
  grind

def regularGap (t z i a j b k s : R) :=
  eight (F t z) (A t z i) (A t z j) (A t z k) (F t z) (A t z a) (A t z b) (A t z s) -
  eight (F t z) (A t z i) (B t z a) (A t z j) (B t z b) (A t z k) (F t z) (A t z s)

def C0 (z i a j b k s : R) :=
  (1+z)^2*join z a b * join z (join z (join z i j) (join z k s)) (c2 z)

def side (z i a j b k s : R) :=
  z^2*i*join z a b*inc z (join z j k)*s*c2 z +
  2*z^3*a*j*join z i b*join z k s +
  z*inc z i*join z a b*join z (join z j k) (c2 z)*s*c2 z +
  2*z*a*j*b*join z (join z i (join z k s)) (c2 z)*c3 z +
  z^2*a*j*b*join z (join z i (join z k s)) (c2 z) +
  2*z*i*j*b*join z (join z a (join z k s)) (c3 z)*c2 z +
  2*z^2*a*j*join z (join z i b) (c2 z)*join z k s +
  a*j*b*join z (join z i (join z k s)) (c6 z) +
  z*a*j*b*inc z (join z i (join z k s))*c4 z

def C2 (z i a j b k s : R) :=
  (1+z)^2*j*(z^2*(inc z (join z i b)*a*k*s + inc z (join z a k)*i*b*s +
    a*b*inc z s*(inc z i*k+inc z k*i)) + z*(1+z^2)*inc z i*inc z k*a*b*s)

theorem regular (t z i a j b k s : R) :
    2*regularGap t z i a j b k s =
      (1-z)^2*(1-t^2)*(2*C0 z i a j b k s +
        t^2*(side z i a j b k s + side z k b j a i s) +
        2*t^4*C2 z i a j b k s) := by
  simp only [regularGap,eight,tr,mul,A,B,F,C0,side,C2,c2,c3,c4,c6,inc,join]
  grind

end WangSorting.BlockPolynomials
