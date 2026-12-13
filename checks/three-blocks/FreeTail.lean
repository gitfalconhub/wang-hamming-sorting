import TailKernel
import ReturnWords

/-! Three separated zero blocks, no exterior pads, arbitrary tail. -/
namespace WangSorting.FreeTail
open WangSorting.BlockPolynomials WangSorting.IntervalCone WangSorting.RunLift
open WangSorting.Crossing WangSorting.BalancedSign
variable {R : Type*} [CommRing R]
set_option maxHeartbeats 27000000
set_option maxRecDepth 6000

def gap (t z a j b k c s : R) :=
  eight (F t z) (A t z j) (A t z k) (F t z) (A t z a) (A t z b) (A t z c) (A t z s) -
  eight (F t z) (B t z a) (A t z j) (B t z b) (A t z k) (B t z c) (F t z) (A t z s)

def n0 (z a j b k c s : R) :=
  c2 z^2 * join z (join z a b) c * inc z (inc z (join z (join z j k) s))

def side1 (z a j b k c s : R) :=
  2*2*z*z*(join z a b)*k*(inc z (join z j c))*s*(c2 z) +
  2*z*b*(join z a k)*c*(inc z (inc z (join z j s)))*(c3 z) +
  2*z*z*b*(join z a k)*c*(inc z (inc z (join z j s))) +
  2*z*(inc z (inc z (join z j k)))*(join z (join z a b) c)*s*(c2 z) +
  2*z*j*k*(join z a c)*(inc z (inc z (inc z (join z b s))))*(c2 z) +
  z*a*(join z j k)*c*(inc z (inc z (join z b s)))*(c3 z) +
  z*z*a*(join z j k)*c*(inc z (inc z (join z b s))) +
  2*z*z*(c2 z)*(tailE z (inc z b) j a s c k) +
  (c4 z)*(tailE z (inc z (inc z (inc z s))) a j b k c) +
  (c3 z)*(tailE z (inc z (inc z (inc z (inc z s)))) a j b k c) +
  2*z*(c4 z)*(tailE z (inc z s) a j b k c) +
  z*(c3 z)*(tailE z (inc z (inc z s)) a j b k c) +
  z*z*(c2 z)*(tailE z (inc z s) a j b k c)

def side2 (z a j b k c s : R) :=
  2*2*z*z*a*j*b*k*(inc z c)*(inc z s)*(c3 z) +
  2*a*j*b*k*c*(inc z (inc z (inc z (inc z s))))*(c5 z) +
  2*z*a*j*b*k*c*(inc z s)*(c6 z) +
  2*z*a*j*b*k*c*(inc z (inc z s))*(c5 z) +
  z*z*a*j*b*k*c*(inc z s)*(c4 z) +
  z*z*a*j*b*k*c*(inc z (inc z s))*(c3 z) +
  2*2*z*z*a*j*b*(inc z k)*(inc z c)*s*(c3 z) +
  (2+1)*z*z*z*a*j*b*k*c*s*(c3 z) +
  2*z*z*j*(inc z b)*k*(join z a c)*s*(c3 z) +
  z*z*z*j*(inc z b)*k*(join z a c)*s +
  z*z*z*j*b*k*(join z a c)*s*(c2 z) +
  2*z*z*z*j*b*k*c*(inc z (join z a s)) +
  2*z*z*z*a*b*(inc z (join z j k))*c*s +
  2*z*z*a*(join z (join z j b) k)*c*s*(c3 z) +
  z*z*z*j*k*(join z a c)*(join z b s) +
  2*z*s*(c5 z)*(path z a j b k c)

def n3 (z a j b k c s : R) := z*c4 z*c4 z*a*j*b*k*c*s

theorem equality (t z a j b k c s : R) :
    4*gap t z a j b k c s = (1-z)^2*(1-t^2)*
      (2*2*n0 z a j b k c s + t^2*(side1 z a j b k c s + side1 z c k b j a s) +
       t^4*(side2 z a j b k c s + side2 z c k b j a s) +
       t^6*(2*2)*n3 z a j b k c s) := by
  simp only [gap,eight,tr,mul,A,B,F,n0,side1,side2,n3,tailE,path,E,c2,c3,c4,c5,c6,inc,join]
  ring

theorem cthree (t z : R) : Centered t z 0 (2+1) :=
  Cadd (c_two t z) (c_one t z)

macro "tail_term" : tactic => `(tactic|
  (apply cpos
   · repeat' first
       | exact tail_pos _ _ _ _ _ _ _ _
       | exact path_centered _ _ _ _ _ _ _
       | exact cg _ _ _
       | exact cz _ _
       | exact ct _ _
       | exact c_one _ _
       | exact c_two _ _
       | exact cthree _ _
       | apply cmul
   · omega))

theorem sign (t z : R) (a j b k c s : ℕ) :
    ∃ p : R, 4*gap t z (geom z a) (geom z j) (geom z b) (geom z k)
        (geom z c) (geom z s) = (1-z)^2*(1-t^2)*p ∧ Pos t z (a+j+b+k+c+s+2) p := by
  rw [equality]
  refine ⟨_,rfl,?_⟩
  simp only [n0,side1,side2,n3,c2_geom,c3_geom,c4_geom,c5_geom,c6_geom,inc_geom,join_geom,
    show t^6=t*t*t*t*t*t by ring,show t^4=t*t*t*t by ring,pow_two,mul_add]
  repeat' first | apply Pos.add | tail_term

end WangSorting.FreeTail
