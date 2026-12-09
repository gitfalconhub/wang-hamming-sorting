import WangSorting.AlternatingKernel
import WangSorting.SixRunFormalFour

namespace WangSorting.Alternating

noncomputable section
open Polynomial Finset WangSorting.SixRunFormal WangSorting.SixRun WangSorting.TraceBridge

/-- A certificate modulo change degree six. Such a remainder vanishes
identically in Wang's cutoff-four Hamming-ball count. -/
def Certified (n : Nat) (p : Enumerator) : Prop := ∃ g e, Good n g ∧ p=g+T^6*e

private theorem cert_zero (n : Nat) : Certified n 0 := ⟨0,0,good_zero n,by ring⟩

private theorem cert_add {n : Nat} {p r : Enumerator}
    (hp : Certified n p) (hr : Certified n r) : Certified n (p+r) := by
  obtain ⟨x,e,hx,ex⟩ := hp
  obtain ⟨y,f,hy,ey⟩ := hr
  exact ⟨x+y,e+f,good_add hx hy,by rw [ex,ey]; ring⟩

private theorem scale {n : Nat} {p : Enumerator} (hp : Good n p) (j : Nat) :
    Good n ((j:Enumerator)*p) := by
  induction j with
  | zero => simpa using good_zero n
  | succ j ih => simpa only [Nat.cast_succ,add_mul,one_mul] using good_add ih hp

private def pp (s : Nat) := fundamental T Q (s+1)^2 * baseTerm 2
private def withoutT (s : Nat) := fundamental T Q (s+1)^2 * (1-T^2)*(1-Q)^2

private theorem pp_factor (s : Nat) : pp s=T^2*withoutT s := by
  unfold pp withoutT baseTerm
  ring

private theorem pp_good (s : Nat) : Good (2*s+2) (pp s) := by
  have h := good_fundamental (good_fundamental (base_good 2 (by decide)) s) s
  rw [show 2*s+2=2+s+s by omega]
  simpa only [pp,pow_two,mul_assoc] using h

private theorem source_eq (s : Nat) : source T Q s = (1+Q)^2*pp s := by
  have h := four_trace T Q s s 0 0
  dsimp only at h
  simp only [Nat.zero_add, pow_one, fundamental] at h
  unfold source sortedTrace pair tm fm pp baseTerm
  rw [←pow_succ,mul_assoc ((_ : Matrix (Fin 2) (Fin 2) Enumerator) ^ (s+1+1)),←pow_succ] at h
  simp only [mul_assoc] at h ⊢
  linear_combination h

private theorem twoI : interval Q 2 = 1+Q := by simp [interval]
private theorem fourI : interval Q 4 = (1+Q)*(1+Q^2) := by simp [interval]; ring

private theorem term_cert (s l : Nat) :
    Certified (2*(s+l+2)) (kernel T Q l * source T Q s) := by
  have hp := pp_good s
  have hz := good_interval (good_interval hp 1) 1
  have hq : Good (2*s+4) ((1+Q)^2*pp s) := by
    convert hz using 1; rw [twoI]; ring
  rw [source_eq]
  cases l with
  | zero =>
    refine ⟨(1+Q)^2*pp s,0,?_,by simp [kernel]⟩
    simpa only [show 2*(s+0+2)=2*s+4 by omega] using hq
  | succ l =>
    let weight := (1+Q)^2*pp s
    let a := ((l+2:Nat):Enumerator)*Q^(l+1)*weight
    let b := T^2*((A l:Enumerator)*Q^l*((1+Q)^2*(1+Q^2)*pp s))
    let c := T^2*((B l:Enumerator)*Q^(l+1)*weight)
    have hA : Good (2*(s+(l+1)+2)) a := by
      have h := scale (good_qpow hq (l+1)) (l+2)
      convert h using 1 <;> first | omega | (dsimp [a,weight]; ring)
    have hB : Good (2*(s+(l+1)+2)) b := by
      have ints := good_interval (good_interval hp 3) 1
      have h := good_tpow (scale (good_qpow ints l) (A l)) 2 (by decide)
      convert h using 1 <;> first | omega | (dsimp [b]; rw [twoI,fourI]; ring)
    have hC : Good (2*(s+(l+1)+2)) c := by
      have h := good_tpow (scale (good_qpow hq (l+1)) (B l)) 2 (by decide)
      convert h using 1 <;> first | omega | (dsimp [c,weight]; ring)
    obtain ⟨e,he⟩ := kernel_low T Q l
    refine ⟨a+b+c,e*(1+Q)^2*withoutT s,good_add (good_add hA hB) hC,?_⟩
    rw [he]
    dsimp only [a,b,c,weight,leading,next]
    rw [pp_factor]
    ring

private theorem conv_cert (n s : Nat) : Certified (2*(n+s+1))
    (convolve (kernel T Q) (fun j=>source T Q (s+j)) n) := by
  induction n generalizing s with
  | zero => exact cert_zero _
  | succ n ih =>
    change Certified _ (kernel T Q n * source T Q (s+0) +
      convolve (kernel T Q) (fun j=>source T Q (s+(j+1))) n)
    have h1 := term_cert s n
    have h2 := ih (s+1)
    rw [Nat.add_zero,show 2*(n+1+s+1)=2*(s+n+2) by omega]
    apply cert_add h1
    simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h2

/-- At every proper Hamming radius an alternating word of even positive length
has a nonnegative original cutoff-four sorting gap, expressed in the trace. -/
theorem diff_nonnegative (n d : Nat) (hd : d<n+1) : 0 ≤ box 4 d (diff T Q (n+1)) := by
  obtain ⟨g,e,hg,h⟩ := conv_cert n 0
  simp only [Nat.zero_add,Nat.add_zero,←diff_convolve] at h hg
  have pos := (hg 4 (by decide)).left d (by omega)
  rw [←boxZ_nat,h,boxZ_add,boxZ_tpow]
  simpa using pos

end
end WangSorting.Alternating
