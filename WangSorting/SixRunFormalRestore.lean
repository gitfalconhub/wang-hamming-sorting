import WangSorting.SixRunFormalPowers

namespace WangSorting.SixRunFormal

open Finset WangSorting.SixRun
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

theorem interval_step (q : R) (j : Nat) :
    interval q (j+2) = (1+q)*interval q (j+1) - q*interval q j := by
  simp only [interval, pow_succ]
  ring

/-- The convolution whose shift weights are centered ordinary intervals. -/
def correction (q : R) (f : Nat → V) (n : Nat) : V :=
  ∑ i ∈ range n, interval q (n-i) • f i

theorem correction_step (q : R) (f : Nat → V) (n : Nat) :
    correction q f (n+2) = (1+q) • correction q f (n+1) - q • correction q f n + f (n+1) := by
  simp only [correction, sum_range_succ, smul_add, smul_sum]
  have hsum : (∑ i ∈ range n, interval q (n+2-i) • f i) =
      (∑ i ∈ range n, (1+q) • (interval q (n+1-i) • f i)) -
        ∑ i ∈ range n, q • (interval q (n-i) • f i) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    rw [show n+2-i=(n-i)+2 by omega, show n+1-i=(n-i)+1 by omega, interval_step]
    simp only [sub_smul, smul_smul]
  rw [hsum]
  simp only [show n+2-n=2 by omega, show n+2-(n+1)=1 by omega,show n+1-n=1 by omega]
  simp [interval, add_comm, add_left_comm, add_assoc, add_smul, sub_eq_add_neg]

/-- Restore one free coordinate. Its correction consists of genuinely shorter
inputs with nonnegative shifted-interval multipliers when q,t are indeterminates. -/
theorem restore_coordinate (q t : R) (f e : Nat → V)
    (h0 : f 0 = e 0) (h1 : f 1 = e 1)
    (hf : ∀ n, f (n+2) = (1+q) • f (n+1) + (q*(t^2-1)) • f n)
    (he : ∀ n, e (n+2) = (1+q) • e (n+1) - q • e n)
    (n : Nat) : f (n+1) = e (n+1) + (q*t^2) • correction q f n := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [correction] using h1
  | one =>
    rw [hf 0, he 0, h0, h1]
    simp [correction,interval,h0]
    module
  | more n ih ih' =>
    rw [hf (n+1), he (n+1), correction_step]
    have hdiff : q*(t^2-1) = q*t^2-q := by ring
    rw [hdiff, sub_smul, ih']
    have hh : q • f (n+1) = q • (e (n+1) + (q*t^2) • correction q f n) :=
      congrArg (fun u : V => q • u) ih
    rw [hh]
    module

end WangSorting.SixRunFormal
