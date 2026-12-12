import BlockPolynomials
import IntervalCone

/-! # Lifting a compressed pair of runs

The linear functional receives the two matrices jointly, so the lengths
of the grouped and original runs always move together. The induction
keeps a compressed initial segment of length h and an ordinary suffix of
length k. Promoting one factor produces a positive correction of size
t² z [h], with the exact shift in the interval index. -/

namespace WangSorting.RunLift

open WangSorting.BlockPolynomials WangSorting.IntervalCone

variable {R : Type*} [CommRing R]

def plus (x y : M R) : M R :=
  ⟨x.p+y.p,x.q+y.q,x.r+y.r,x.s+y.s⟩

def scale (r : R) (x : M R) : M R :=
  ⟨r*x.p,r*x.q,r*x.r,r*x.s⟩

def Joint (D : M R → M R → R) : Prop :=
  ∀ (x y u v : M R) (r : R),
    D (plus x (scale r u)) (plus y (scale r v)) = D x y + r * D u v

theorem mul_joint_left (x u y : M R) (r : R) :
    mul (plus x (scale r u)) y = plus (mul x y) (scale r (mul u y)) := by
  simp only [mul,plus,scale]
  congr 1 <;> ring

theorem mul_joint_right (x y v : M R) (r : R) :
    mul x (plus y (scale r v)) = plus (mul x y) (scale r (mul x v)) := by
  simp only [mul,plus,scale]
  congr 1 <;> ring

theorem tr_joint (x u : M R) (r : R) :
    tr (plus x (scale r u)) = tr x + r * tr u := by
  simp only [tr,plus,scale]
  ring

def unitM : M R := ⟨1,0,0,1⟩

theorem unit_mul (x : M R) : mul unitM x = x := by
  cases x
  simp [mul,unitM]

theorem mul_unit (x : M R) : mul x unitM = x := by
  cases x
  simp [mul,unitM]

theorem assoc (x y w : M R) : mul (mul x y) w = mul x (mul y w) := by
  simp only [mul]
  congr 1 <;> ring

def step (color : Bool) (t z : R) : M R :=
  if color then ⟨z,t,t*z,1⟩ else ⟨1,t*z,t,z⟩

/-- Ordinary power of the transfer for one constant-color run. -/
def rp (color : Bool) (t z : R) : ℕ → M R
  | 0 => unitM
  | n+1 => mul (step color t z) (rp color t z n)

theorem rp_add (color : Bool) (t z : R) (a b : ℕ) :
    rp color t z (a+b) = mul (rp color t z a) (rp color t z b) := by
  induction a with
  | zero => rw [Nat.zero_add,rp,unit_mul]
  | succ a ih => simp only [Nat.succ_add,rp,ih,assoc]

/-- The same run with at most one change. -/
def comp (color : Bool) (t z : R) (h : ℕ) : M R :=
  if color then B t z (geom z h) else A t z (geom z h)

theorem comp_zero (color : Bool) (t z : R) : comp color t z 0 = unitM := by
  cases color <;> simp [comp,geom,A,B,unitM]

theorem comp_step (color : Bool) (t z : R) (h : ℕ) :
    mul (comp color t z h) (step color t z) =
      plus (comp color t z (h+1)) (scale (t^2*z*geom z h) unitM) := by
  cases color <;> simp only [mul,comp,step,plus,scale,unitM,A,B,geom_head,
    Bool.false_eq_true,↓reduceIte] <;> congr 1 <;> ring

theorem promote (color : Bool) (t z : R) (h k : ℕ) :
    mul (comp color t z h) (rp color t z (k+1)) =
      plus (mul (comp color t z (h+1)) (rp color t z k))
        (scale (t^2*z*geom z h) (rp color t z k)) := by
  rw [rp,← assoc,comp_step,mul_joint_left,unit_mul]

/-- Any jointly linear comparison certified for each compressed length
through n also holds for the two ordinary runs of length n. The first
run is always false. The second may be false or true. -/
theorem lift_run (t z : R) (color : Bool) (D : M R → M R → R) (hD : Joint D)
    (n c : ℕ) (base : ∀ h ≤ n, ∃ p : R,
      D (comp false t z h) (comp color t z h) = (1-z)^2*(1-t^2)*p ∧
      Pos t z (h+c) p) :
    ∃ p : R, D (rp false t z n) (rp color t z n) = (1-z)^2*(1-t^2)*p ∧
      Pos t z (n+c) p := by
  have grow : ∀ k h, h+k ≤ n → ∃ p : R,
      D (mul (comp false t z h) (rp false t z k)) (mul (comp color t z h) (rp color t z k)) =
        (1-z)^2*(1-t^2)*p ∧ Pos t z (h+k+c) p := by
    intro k
    induction k with
    | zero =>
      intro h hh
      simpa only [rp,mul_unit,Nat.add_zero] using base h (by omega)
    | succ k ih =>
      intro h hh
      obtain ⟨p,hp,pp⟩ := ih (h+1) (by omega)
      obtain ⟨q,hq,pq⟩ := ih 0 (by omega)
      simp only [comp_zero,unit_mul,Nat.zero_add] at hq pq
      rw [promote,promote,hD,hp,hq]
      refine ⟨p + t^2*z*geom z h*q, by ring, Pos.add ?_ ?_⟩
      · rw [show h+k.succ+c = h+1+k+c by omega]
        exact pp
      · cases h with
        | zero =>
          simp only [geom,Finset.range_zero,Finset.sum_empty,mul_zero,zero_mul]
          exact Pos.zero _
        | succ i =>
          have ht : Pos t z 0 (t^2) := by
            rw [pow_two]
            exact Pos.mul Pos.tee Pos.tee
          have hz : Pos t z 2 (t^2*z) := Pos.mul ht Pos.zed
          rw [show i.succ+k.succ+c = 2+i+(k+c) by omega]
          exact Pos.mul (Pos.mul hz (Pos.geom i)) pq
  simpa only [comp_zero,unit_mul,Nat.zero_add] using grow n 0 (by omega)

end WangSorting.RunLift
