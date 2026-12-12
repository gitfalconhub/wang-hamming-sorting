import WangSorting.MarkedRuns

namespace WangSorting.LowerRadiusLedger
open Finset WangEight.Words LongRun
open SecondBoundary.WordBridge SecondBoundary.ListSplit SecondBoundary.OrdinaryGap
open SecondBoundary.ShellCorrections SecondBoundary.LowerClassification SecondBoundary.TripleSorting

/-- Twice the signed correction, also at higher offsets and for either constant.
The argument t is mismatch minus the middle height. -/
def fee (r : ℕ) (u : Fin 2) (M t : ℤ) : ℤ :=
  if t < 0 then 0 else if t = 0 then atZero r u M else
  match r with
  | 0 => if u = 0 then (M+t+1)*((t+1)*(M+t)-2)
    else (t-1)*(2-t*(M+t-1))
  | 1 => 2*(t*(M+t)-1)
  | 2 => if u = 0 then -2*(M+t+1) else 2*(t-1)
  | 3 => -2
  | _ => 0

theorem fee_exact {a} (y : Word (a+1)) (b : ℕ) (t : ℤ) :
    lower y b (-t) = fee (jumps y) (y 0) (b+1:ℕ) t := by
  unfold fee
  rcases lt_trichotomy t 0 with h|h|h
  · rw [lower,if_neg (by omega),if_pos h]
  · subst t
    rw [neg_zero,at_zero,if_neg (by decide),if_pos rfl]
  rw [lower,if_pos (by omega),if_neg (by omega : ¬(-t=0 ∧ _)),
    if_neg (by omega),if_neg h.ne']
  generalize jumps y = r
  match r with
  | 0 | 1 | 2 | 3 | k+4 =>
    by_cases z : y 0=0 <;> simp [poly,z] <;> ring

def shellFee {a} (B : Word (a+1)) (b h : ℕ) : ℤ :=
  ∑ y : Word (a+1), fee (jumps y) (y 0) (b+1:ℕ) ((hammingDist y B:ℤ)-h)

theorem sum_exact {a} (B : Word (a+1)) (b h : ℕ) :
    lowerSum B b h = shellFee B b h := by
  apply sum_congr rfl
  intro y _
  rw [← fee_exact, neg_sub]
  rfl

/-- Ordinary cutoff-four gap, retaining the grouped correction for any weight.
No length-to-variation or height hypothesis is needed. -/
theorem signed_gap {w z} (B : Fin (w+z+1) → Bool) (d b : ℕ)
    (wt : (List.ofFn B).count true=w+1)
    (proper : 2*d<w+z+1+(b+1)) :
    let n := w+z+1+(b+1)
    let C := fun _ : Fin (w+1) => true
    2*gap (List.ofFn B ++ List.replicate (b+1) false) 4 d =
      8*((n-2*d-1:ℕ):ℤ)*count101 (List.ofFn B) +
      (∑ h ∈ heights n d, shellFee (bits B) b h) -
      (∑ h ∈ heights n d, shellFee (bits C) (b+z) h) := by
  let C := fun _ : Fin (w+1) => true
  have same : sortedWord (List.ofFn B ++ List.replicate (b+1) false) =
      List.ofFn C ++ List.replicate (b+z+1) false := by
    rw [sorted_with_tail,grouped_of_weight B wt,grouped_list,List.append_assoc]
    simp only [List.replicate_append_replicate,C,List.ofFn_const]
    rw [show z+(b+1)=b+z+1 by omega]
  have eq := ordinary_volume_partition (b:=b) B d proper
  have ref := ordinary_volume_partition (b:=b+z) C d (by omega)
  dsimp only at eq ref ⊢
  rw [show w+1+(b+z+1)=w+z+1+(b+1) by omega] at ref
  have per (h : ℕ) : polynomialSum (bits B) b h - polynomialSum (bits C) (b+z) h =
      16*(count101 (List.ofFn B):ℤ) := by
    rw [← grouped_short w z,polynomial_difference B wt]
  have step := sum_congr (s₁:=heights (w+z+1+(b+1)) d) rfl (fun h _ => per h)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,
    show (heights (w+z+1+(b+1)) d).card=w+z+1+(b+1)-2*d-1 by
      simp only [heights,Nat.card_Ioo]; omega] at step
  rw [gap,same]
  unfold value
  simp only [sum_exact] at eq ref
  dsimp only [C] at step ref
  linarith

end WangSorting.LowerRadiusLedger
