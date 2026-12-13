import Crossing
import ThreeGrades

/-! Return boundary with three blocks. The factor four clears the
denominators of a positive combination found by linear programming. -/
namespace WangSorting.ThreeReturn
open WangSorting.BlockPolynomials WangSorting.Crossing WangSorting.ThreeGrades
open WangSorting.IntervalCone WangSorting.BalancedSign
variable {R : Type*} [CommRing R]
set_option maxRecDepth 9000
set_option maxHeartbeats 26000000

def b1four (z i a j b k c : R) :=
  2*z*(join z a b)*(inc z (inc z (join z (join z i j) k)))*c*(c2 z) +
  z*z*b*(join z (join z (join z i a) j) k)*c*(c2 z) +
  2*z*b*(inc z (inc z (join z (join z i j) k)))*(join z a c)*(c2 z) +
  z*z*a*(join z (join z (join z i j) b) k)*c*(c2 z) +
  2*z*(join z i j)*k*(inc z (inc z (join z (join z a b) c)))*(c2 z) +
  2*z*j*(join z i k)*(inc z (inc z (join z (join z a b) c)))*(c2 z) +
  z*z*j*k*(join z (join z (join z i a) b) c)*(c2 z) +
  2*z*a*(inc z (inc z (join z (join z i j) k)))*(join z b c)*(c2 z) +
  2*z*i*(join z j k)*(inc z (inc z (join z (join z a b) c)))*(c2 z) +
  z*z*a*k*(join z (join z (join z i j) b) c)*(c2 z) +
  z*z*i*b*(join z (join z (join z a j) k) c)*(c2 z) +
  z*z*i*j*(join z (join z (join z a b) k) c)*(c2 z) +
  2*z*a*(c4 z)*(E z (inc z i) j b k c) +
  z*z*a*(c2 z)*(E z (inc z i) j b k c) +
  2*z*z*j*(c2 z)*(E z (inc z i) a b k c) +
  z*z*j*(c2 z)*(E z (inc z i) a b k c) +
  z*z*i*(c2 z)*(E z (inc z j) a c k b) +
  2*z*b*(c4 z)*(E z (inc z i) a j k c) +
  z*z*i*(c2 z)*(E z (inc z b) j a c k) +
  2*z*z*b*(c2 z)*(E z (inc z a) i c k j) +
  z*z*a*(c2 z)*(E z (inc z b) j i c k) +
  z*z*k*(c2 z)*(E z (inc z i) a j b c) +
  2*z*z*a*(c2 z)*(E z (inc z k) b j i c) +
  2*z*z*k*(c2 z)*(E z (inc z j) a i c b) +
  z*z*k*(c2 z)*(E z (inc z j) a i c b) +
  2*(inc z c)*(c4 z)*(E z (inc z (inc z i)) a j b k) +
  z*z*c*(c2 z)*(E z (inc z i) a j b k) +
  2*z*i*(c4 z)*(E z (inc z c) a j b k) +
  2*z*z*i*(c2 z)*(E z (inc z c) a j b k) +
  2*(c2 z)*(E z (inc z (inc z (inc z (inc z (join z i c))))) a j b k) +
  2*z*z*c*(c2 z)*(E z (inc z a) i k b j) +
  z*z*c*(c2 z)*(E z (inc z a) i k b j) +
  2*z*j*(c4 z)*(E z (inc z c) i a b k) +
  z*z*j*(c2 z)*(E z (inc z c) i a b k) +
  2*z*z*b*(c2 z)*(E z (inc z c) i a j k) +
  2*z*k*(c4 z)*(E z (inc z c) i a j b)

def b0 (z i a j b k c : R) :=
  c2 z^2 * inc z (join z (join z i j) k) * inc z (join z (join z a b) c)
def gap (t z i a j b k c : R) :=
  eight (F t z) (A t z i) (A t z j) (A t z k) (F t z) (A t z a) (A t z b) (A t z c) -
  eight (F t z) (A t z i) (B t z a) (A t z j) (B t z b) (A t z k) (B t z c) (G t z)

theorem identity (t z i a j b k c : R) :
    4 * gap t z i a j b k c = (1-z)^2*(1-t^2)*
      (2*2*b0 z i a j b k c + t^2*b1four z i a j b k c + t^4*(2*2)*b2 z i a j b k c) := by
  simp only [gap,eight,tr,mul,A,B,F,G,b0,b1four,E,b2,two,inc,join,c2,c3,c4,c5]
  ring

macro "crossing_term" : tactic => `(tactic|
  (apply cpos
   · repeat' first
       | exact crossing _ _ _ _ _ _ _
       | exact cg _ _ _
       | exact cz _ _
       | exact ct _ _
       | exact c_one _ _
       | exact c_two _ _
       | apply cmul
   · omega))

theorem sign (t z : R) (i a j b k c : ℕ) :
    ∃ p : R, 4*gap t z (geom z i) (geom z a) (geom z j) (geom z b) (geom z k)
        (geom z c) = (1-z)^2*(1-t^2)*p ∧ Pos t z (i+a+j+b+k+c+2) p := by
  rw [identity]
  refine ⟨_,rfl,?_⟩
  simp only [b0,b1four,b2,two,c2_geom,c3_geom,c4_geom,c5_geom,
    inc_geom,join_geom,show t^4=t*t*t*t by ring,show z^3=z*z*z by ring,pow_two,mul_add]
  repeat' first | apply Pos.add | crossing_term

end WangSorting.ThreeReturn
