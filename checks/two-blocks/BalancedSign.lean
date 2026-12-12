import BlockPolynomials
import IntervalCone

/-! Center bookkeeping for interval products. An empty geometric sum
vanishes, so in the auxiliary statement its formal center may be negative. -/
namespace WangSorting.BalancedSign
open Finset WangSorting.BlockPolynomials WangSorting.IntervalCone
set_option maxHeartbeats 2200000
variable {R : Type*} [CommRing R]

theorem geom_tail (z : R) (m : ℕ) : 1+(z-1)*geom z m = z^m := by
  induction m with
  | zero => simp [geom]
  | succ m ih =>
    unfold geom at ih ⊢
    rw [sum_range_succ,pow_succ]
    linear_combination ih

theorem join_geom (z : R) (m n : ℕ) : join z (geom z m) (geom z n) = geom z (m+n) := by
  rw [join,geom_tail]
  unfold geom
  rw [sum_range_add,mul_sum]
  simp only [pow_add]

theorem inc_geom (z : R) (n : ℕ) : inc z (geom z n) = geom z (n+1) := by
  have h := join_geom z 1 n
  simpa [inc,join,show geom z 1 = 1 by simp [geom],Nat.add_comm 1 n] using h

theorem c2_geom (z : R) : c2 z = geom z 2 := by
  simp [c2,geom,sum_range_succ]

theorem c3_geom (z : R) : c3 z = geom z 3 := by
  simp [c3,geom,sum_range_succ]

theorem c4_geom (z : R) : c4 z = geom z 4 := by
  simp [c4,geom,sum_range_succ]

theorem c5_geom (z : R) : c5 z = geom z 5 := by
  simp [c5,geom,sum_range_succ]

theorem c6_geom (z : R) : c6 z = geom z 6 := by
  simp [c6,geom,sum_range_succ]

theorem one_add_geom (z : R) : 1+z = geom z 2 := c2_geom z

def Centered (t z : R) (i : ℤ) (p : R) : Prop :=
  p = 0 ∨ ∃ k : ℕ, i = (k:ℤ) ∧ Pos t z k p

theorem cg (t z : R) (n : ℕ) : Centered t z ((n:ℤ)-1) (geom z n) := by
  cases n with
  | zero => exact Or.inl (by simp [geom])
  | succ n => exact Or.inr ⟨n,by omega,Pos.geom n⟩

theorem cz (t z : R) : Centered t z 2 z :=
  Or.inr ⟨2,rfl,Pos.zed⟩

theorem ct (t z : R) : Centered t z 0 t :=
  Or.inr ⟨0,rfl,Pos.tee⟩

theorem c_one (t z : R) : Centered t z 0 1 :=
  Or.inr ⟨0,rfl,Pos.one⟩

theorem c_two (t z : R) : Centered t z 0 2 :=
  Or.inr ⟨0,rfl,by rw [show (2:R)=1+1 by ring]; exact Pos.add Pos.one Pos.one⟩

variable {t z p q : R} {i j : ℤ}

theorem cmul (h : Centered t z i p) (k : Centered t z j q) :
    Centered t z (i+j) (p*q) := by
  rcases h with e|⟨a,rfl,ha⟩
  · exact Or.inl (by rw [e,zero_mul])
  rcases k with e|⟨b,rfl,hb⟩
  · exact Or.inl (by rw [e,mul_zero])
  exact Or.inr ⟨a+b,by omega,Pos.mul ha hb⟩

theorem cpos {n : ℕ} (h : Centered t z i p) (e : i = (n:ℤ)) : Pos t z n p := by
  rcases h with a|⟨k,hk,hp⟩
  · rw [a]; exact Pos.zero _
  rw [show n=k by omega]; exact hp


/-- Solve a single monomial after rewriting joins, increments and small
geometric sums. The model includes intervals of length zero. -/
macro "cone_term" : tactic => `(tactic|
  (apply cpos
   · repeat' first
       | exact cg _ _ _
       | exact cz _ _
       | exact ct _ _
       | exact c_one _ _
       | exact c_two _ _
       | apply cmul
   · omega))

theorem balanced_sign (t z : R) (i a j b : ℕ) :
    ∃ p : R, balancedGap t z (geom z i) (geom z a) (geom z j) (geom z b) =
      (1-z)^2*(1-t^2)*p ∧ Pos t z (i+a+j+b+2) p := by
  rw [balanced]
  refine ⟨_,rfl,?_⟩
  apply Pos.add
  · simp only [bal0,one_add_geom,join_geom,inc_geom,pow_two]
    cone_term
  simp only [bal1,c2_geom,c3_geom,c5_geom,inc_geom,join_geom,pow_two,mul_add]
  repeat' first | apply Pos.add | cone_term

end WangSorting.BalancedSign
