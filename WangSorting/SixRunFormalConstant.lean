import WangSorting.SixRunFormalAtoms
import WangSorting.SixRunFormalRestore
import WangSorting.SixRunFormalVolume

namespace WangSorting.SixRunFormal
noncomputable section
open Polynomial Finset WangSorting.TraceBridge WangSorting.SixRun WangSorting.RunDifferences

/-- A genuine run fundamental contains only positively restoring intervals. -/
theorem good_fundamental {n : Nat} {p : Enumerator} (hp : Good n p) (g : Nat) :
    Good (n+g) (fundamental T Q (g+1)*p) := by
  let f := fun i => fundamental T Q (i+1)*p
  let e := fun i => interval Q (i+1)*p
  have hr (m : Nat) : f (m+1) = e (m+1) + (Q*T^2) • correction Q f m := by
    apply restore_coordinate Q T f e
    · simp [f,e,fundamental,interval]
    · simp [f,e,fundamental,interval]
    · intro i; simp only [f,fundamental,smul_eq_mul]; ring
    · intro i; unfold e; rw [show i+2+1=(i+1)+2 by omega,interval_step]; simp only [smul_eq_mul]; ring
  change Good (n+g) (f g)
  induction g using Nat.strong_induction_on with
  | h g ih =>
    cases g with
    | zero => simpa [f,fundamental] using hp
    | succ m =>
      rw [hr, correction, smul_sum]
      apply good_add (good_interval hp (m+1))
      apply Finset.sum_induction _ (fun u => Good (n+(m+1)) u) (fun _ _ => good_add) (good_zero _)
      intro i hi
      have hi' := mem_range.mp hi
      have hh := good_shift (ih i (by omega)) (m-i-1)
      rw [show n+i+(m-i-1)+2=n+(m+1) by omega,show m-i-1+1=m-i by omega] at hh
      simpa [smul_eq_mul,mul_assoc] using hh

theorem constant_trace {S : Type*} [CommRing S] (t q : S) (a b : Nat) :
    Matrix.trace ((transfer true t q)^(a+1)*(transfer true t q)^(b+1)) -
      Matrix.trace ((transfer true t q)^(a+1)*(transfer false t q)^(b+1)) =
    (1-t^2)*(1-q)^2*fundamental t q (a+1)*fundamental t q (b+1) := by
  rw [power_fundamental true t q a,power_fundamental true t q b,power_fundamental false t q b]
  simp only [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_one,one_mul,
    Matrix.trace_add,Matrix.trace_smul,smul_eq_mul]
  simp [transfer,Matrix.trace,Fin.sum_univ_two]
  ring

/-- Wang's comparison to the constant center for every nonconstant sorted word,
every even cutoff and every proper radius. -/
theorem sorted_le_constant (a b k d : Nat) (hk : k%2=0) (hd : 2*d<a+b+2) :
    let s := runBits [(true,a+1),(false,b+1)]
    let c := runBits [(true,a+1),(true,b+1)]
    WangEight.Original.volume s.length k d (asWord s) ≤
      WangEight.Original.volume c.length k d (asWord c) := by
  dsimp only
  have hp := good_fundamental (good_fundamental (base_good 0 (by decide)) b) a
  have h := (hp k hk).left d (by omega)
  rw [boxZ_nat] at h
  have he : fundamental T Q (a+1)*(fundamental T Q (b+1)*baseTerm 0) =
      (1-T^2)*(1-Q)^2*fundamental T Q (a+1)*fundamental T Q (b+1) := by
    unfold baseTerm; ring
  rw [he,← constant_trace, map_sub,sub_nonneg] at h
  have H (c : Bool) : box k d (Matrix.trace ((transfer true T Q)^(a+1)*(transfer c T Q)^(b+1))) =
      (WangEight.Original.volume (runBits [(true,a+1),(c,b+1)]).length k d
        (asWord (runBits [(true,a+1),(c,b+1)])) : ℤ) := by
    simpa [runProduct] using even_run_volume [(true,a+1),(c,b+1)] (by simp [runBits]) k d hk
  rw [H false,H true] at h
  exact_mod_cast h

end
end WangSorting.SixRunFormal
