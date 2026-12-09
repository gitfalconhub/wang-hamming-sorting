import WangSorting.AlternatingAlgebra

namespace WangSorting.Alternating

variable {R : Type*} [CommRing R]

def A (n : Nat) := (n+3).choose 3
def B (n : Nat) := 2*(n+2).choose 3

private theorem accelA (n : Nat) : A (n+2) + A n = 2*A (n+1) + (n+3) := by
  unfold A
  simp only [show n+2+3=(n+3)+1+1 by omega,show n+1+3=(n+3)+1 by omega]
  simp only [Nat.choose_succ_succ,Nat.choose_one_right,Nat.choose_zero_right]
  omega

private theorem accelB (n : Nat) : B (n+2) + B n = 2*B (n+1) + 2*(n+2) := by
  unfold B
  simp only [show n+2+2=(n+2)+1+1 by omega,show n+1+2=(n+2)+1 by omega]
  simp only [Nat.choose_succ_succ,Nat.choose_one_right,Nat.choose_zero_right]
  omega

def leading (q : R) (n : Nat) : R := (n+2:Nat)*q^(n+1)
def next (q : R) (n : Nat) : R := q^n * ((A n:R)*(1+q^2)+(B n:R)*q)

private theorem carry (t q a b c x y z e f : R) (h0 : 2*q*b-q^2*a=c)
    (h2 : 2*q*y-q^2*x+(1+q^2)*b+2*q^2*a=z) :
    ∃ r, trC t q*(b+t^2*y+t^4*f) - detC t q*(a+t^2*x+t^4*e) =
      c+t^2*z+t^4*r := by
  refine ⟨trC t q*f-detC t q*e+(1+q^2)*y+(2-t^2)*q^2*x-q^2*a,?_⟩
  rw [←h0,←h2]
  unfold trC detC
  ring

/-- Through change degree two the two-letter response has a central constant
slice and a symmetric three-site quadratic slice with nonnegative weights. -/
theorem kernel_low (t q : R) (n : Nat) : ∃ e,
    kernel t q (n+1) = leading q n + t^2*next q n + t^4*e := by
  induction n using Nat.twoStepInduction with
  | zero =>
    refine ⟨0,?_⟩
    norm_num [kernel,trC,leading,next,A,B,Nat.choose]
  | one =>
    refine ⟨(1+q^2)^2-q^2,?_⟩
    norm_num [kernel,trC,detC,leading,next,A,B,Nat.choose]
    ring
  | more n h0 h1 =>
    obtain ⟨e,he⟩ := h0
    obtain ⟨f,hf⟩ := h1
    change ∃ r, trC t q * kernel t q (n+1+1) - detC t q*kernel t q (n+1) =
      leading q (n+2) + t^2*next q (n+2) + t^4*r
    rw [hf,he]
    apply carry
    · simp [leading,pow_succ]; ring
    · have hA : (A (n+2):R) + A n = 2*A (n+1)+(n+3:Nat) := by
        simpa using congrArg (fun u : Nat => (u:R)) (accelA n)
      have hB : (B (n+2):R) + B n = 2*B (n+1)+2*(n+2:Nat) := by
        simpa using congrArg (fun u : Nat => (u:R)) (accelB n)
      simp only [Nat.cast_add,Nat.cast_ofNat] at hA hB
      simp [next,leading,pow_succ]
      linear_combination -(q^n*q^2*(1+q^2))*hA - (q^n*q^3)*hB

end WangSorting.Alternating
