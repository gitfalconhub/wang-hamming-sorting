import WangSorting.SixRunFormalPowers

namespace WangSorting.Alternating

open Matrix WangSorting.RunDifferences WangSorting.SixRunFormal
variable {R : Type*} [CommRing R]

def trC (t q : R) := 2*q+t^2*(1+q^2)
def detC (t q : R) := q^2*(1-t^2)^2
def tm (t q : R) := transfer true t q
def fm (t q : R) := transfer false t q
def pair (t q : R) := tm t q * fm t q

theorem pair_ch (t q : R) : (pair t q)^2 =
    trC t q • pair t q - detC t q • (1 : Matrix (Fin 2) (Fin 2) R) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [trC,detC,pair,tm,fm,transfer,Matrix.mul_apply,Fin.sum_univ_two,pow_two] <;> ring

private theorem adj_sandwich (t q : R) :
    fm t q * (trC t q • (1:Matrix (Fin 2) (Fin 2) R) - pair t q) * tm t q =
      detC t q • (1 : Matrix (Fin 2) (Fin 2) R) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [trC,detC,pair,tm,fm,transfer,Matrix.mul_apply,Matrix.vecMul, dotProduct,Fin.sum_univ_two,pow_two] <;> ring

def sortedTrace (t q : R) (n : Nat) := (tm t q ^ n * fm t q ^ n).trace
def altTrace (t q : R) (n : Nat) := (pair t q ^ n).trace
def diff (t q : R) (n : Nat) := sortedTrace t q n - altTrace t q n
def source (t q : R) (n : Nat) := sortedTrace t q (n+2) -
  (tm t q ^ (n+1) * fm t q ^ (n+1) * pair t q).trace

/-- The inhomogeneous term is the sorting gap of a four-run word. -/
theorem diff_step (t q : R) (n : Nat) : diff t q (n+2) =
    trC t q * diff t q (n+1) - detC t q * diff t q n + source t q n := by
  let A := tm t q
  let B := fm t q
  let C := pair t q
  let V := trC t q • (1 : Matrix (Fin 2) (Fin 2) R) - C
  have mid : (A ^ (n+1) * B ^ (n+1) * V).trace=detC t q * (A ^ n * B ^ n).trace := by
    rw [pow_succ' A,pow_succ B]
    calc
      _ = (A * (A^n*B^n*(B*V))).trace := by simp only [mul_assoc]
      _ = ((A^n*B^n*(B*V))*A).trace := Matrix.trace_mul_comm _ _
      _ = ((A^n*B^n)*(B*V*A)).trace := by simp only [mul_assoc]
      _ = _ := by rw [show B*V*A=detC t q • 1 from adj_sandwich t q,Matrix.mul_smul,mul_one,Matrix.trace_smul,smul_eq_mul]
  dsimp only [V] at mid
  rw [mul_sub,Matrix.mul_smul,mul_one,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul] at mid
  have alt : (C^(n+2)).trace = trC t q*(C^(n+1)).trace-detC t q*(C^n).trace := by
    rw [pow_add,show C^2=trC t q • C-detC t q • 1 from pair_ch t q,mul_sub,Matrix.mul_smul,
      Matrix.mul_smul,mul_one,←pow_succ,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul]
  change _ - (C^(n+2)).trace = trC t q * ((A^(n+1)*B^(n+1)).trace-(C^(n+1)).trace) -
    detC t q * ((A^n*B^n).trace-(C^n).trace) + (_-(A^(n+1)*B^(n+1)*C).trace)
  dsimp only [sortedTrace] at *
  rw [alt]
  linear_combination -mid

def kernel (t q : R) : Nat→R
  | 0 => 1
  | 1 => trC t q
  | n+2 => trC t q*kernel t q (n+1)-detC t q*kernel t q n

def convolve (K : Nat→R) (p : Nat→R) : Nat→R
  | 0 => 0
  | n+1 => K n*p 0 + convolve K (fun j=>p (j+1)) n

private theorem conv_step (t q : R) (p : Nat→R) (n : Nat) :
    convolve (kernel t q) p (n+2) = trC t q * convolve (kernel t q) p (n+1)
      - detC t q * convolve (kernel t q) p n + p (n+1) := by
  induction n generalizing p with
  | zero => simp [convolve,kernel]
  | succ n ih =>
    change kernel t q (n+2)*p 0 + convolve _ (fun j=>p (j+1)) (n+2) =
      trC t q * (kernel t q (n+1)*p 0+convolve _ (fun j=>p (j+1)) (n+1)) -
      detC t q * (kernel t q n*p 0+convolve _ (fun j=>p (j+1)) n) + p (n+2)
    rw [ih,kernel]
    ring

theorem diff_convolve (t q : R) (n : Nat) :
    diff t q (n+1) = convolve (kernel t q) (source t q) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [diff,sortedTrace,altTrace,pair,convolve]
  | one =>
    have h := diff_step t q 0
    simpa [diff,sortedTrace,altTrace,pair,convolve,kernel] using h
  | more n h1 h2 =>
    rw [show n+2+1=(n+1)+2 by omega,diff_step,conv_step]
    rw [show n+1+1=(n+1)+1 from rfl,h2,h1]

end WangSorting.Alternating
