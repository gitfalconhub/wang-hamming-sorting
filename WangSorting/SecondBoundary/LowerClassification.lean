import WangSorting.SecondBoundary.ShellCorrections

namespace WangSorting.SecondBoundary.LowerClassification

open Finset WangEight.Words _root_.WangSorting.SecondBoundary.WordBridge _root_.WangSorting.SecondBoundary.ShellCorrections

private theorem zero_tail_budget {a} (p : Word (a+1)) (b : ℕ) :
    budget p (fun _ : Fin (b+1) => 0) = jumps p +
      (if p (Fin.last a) ≠ 0 then 1 else 0) + (if p 0 ≠ 0 then 1 else 0) := by
  change jumps p + jumps (fun _ : Fin (b+1) => (0:Fin 2)) + _ + _ = _
  simp only [jumps,ne_eq,not_true_eq_false,filter_false,card_empty,add_zero]
  congr 1
  change (if (0:Fin 2) ≠ p 0 then 1 else 0) = _
  by_cases h : p 0=0 <;> simp [h,eq_comm]

def atZero (rank : ℕ) (first : Fin 2) (M : ℤ) : ℤ :=
  if first=0 then
    match rank with
    | 0 => M*(M-1)
    | 2 => -2*M
    | 4 => 2
    | _ => 0
  else 0

private theorem zero_arithmetic (rank : ℕ) (u v : Fin 2) (M : ℤ)
    (par : (rank+(if v≠u then 1 else 0)) % 2 = 0) :
    (if rank+(if v≠0 then 1 else 0)+(if u≠0 then 1 else 0)≤4 then (2:ℤ) else 0)
      - poly rank u M 0 = atZero rank u M := by
  match rank with
  | 0 | 1 | 2 | 3 | 4 =>
    fin_cases u <;> fin_cases v <;> norm_num [poly,atZero] at * <;> ring
  | k+5 =>
    have gt : ¬ k+5+(if v≠0 then 1 else 0)+(if u≠0 then 1 else 0)≤4 := by omega
    simp only [if_neg gt,poly,atZero]
    split <;> simp

theorem at_zero {a} (p : Word (a+1)) (b : ℕ) :
    lower p b 0 = atZero (jumps p) (p 0) (b+1:ℕ) := by
  have par := WangEight.Normalization.circular_is_even p
  rw [WangEight.Normalization.circular_eq_jumps] at par
  simp only [lower,le_refl,if_true,true_and,zero_tail_budget]
  exact zero_arithmetic _ _ _ _ par

theorem high_below {a} (p : Word (a+1)) (b : ℕ) (q : ℤ) (neg : q<0) (rank : 4≤jumps p) :
    lower p b q = 0 := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le rank
  rw [lower,if_pos neg.le,if_neg (by omega : ¬(q=0 ∧ _)),hk,Nat.add_comm 4 k]
  rfl

/-- Literal zero-ended prefix counts by change rank and by mismatch height. -/
def boundaryCount {a} (B : Word (a+1)) (rank h : ℕ) :=
  (univ.filter fun p : Word (a+1) => jumps p=rank ∧ p 0=0 ∧ hammingDist p B = h).card

/-- At an old or doubled second-boundary height, only saturated zero prefixes
and the two-change zero-end polynomial fee can remain, assuming the literal
rank-three cap and the strict zero-constant margin. -/
theorem lowerSum_boundary {a} (B : Word (a+1)) (b h : ℕ)
    (low : ∀ p : Word (a+1), jumps p ≤ 3 → hammingDist p B ≤ h)
    (zero : ∀ p : Word (a+1), jumps p=0 → p 0=0 → hammingDist p B < h) :
    lowerSum B b h = 2*(boundaryCount B 4 h:ℤ) -
      2*(b+1:ℕ)*(boundaryCount B 2 h:ℤ) := by
  let M : ℤ := (b+1:ℕ)
  have row (p : Word (a+1)) :
      lower p b (weightAt p B h) =
      (if jumps p=4 ∧ p 0=0 ∧ hammingDist p B=h then 2 else 0) -
      (if jumps p=2 ∧ p 0=0 ∧ hammingDist p B=h then 2*M else 0) := by
    by_cases eq : hammingDist p B=h
    · rw [show weightAt p B h=0 by simp [weightAt,eq],at_zero]
      simp only [eq,and_true]
      by_cases first : p 0=0
      · have nz : jumps p≠0 := by intro j; have := zero p j first; omega
        simp only [atZero,if_pos first]
        generalize jr : jumps p = r at *
        match r with
        | 0 => contradiction
        | 1 | 2 | 3 | 4 | u+5 => simp [M,first]
      · simp [atZero,first]
    · have lb : lower p b (weightAt p B h) = 0 := by
        by_cases below : h<hammingDist p B
        · have rank : 4≤jumps p := by by_contra! contra; have := low p (by omega); omega
          apply high_below _ _ _ _ rank
          unfold weightAt
          omega
        · rw [lower,if_neg]
          unfold weightAt
          omega
      simp [lb,eq]
  unfold lowerSum
  rw [sum_congr rfl (fun p _ => row p),sum_sub_distrib]
  simp only [boundaryCount,← Finset.sum_filter,sum_const,nsmul_eq_mul]
  ring

theorem lowerSum_short {a} (B : Word (a+1)) (b h : ℕ) (short : a+1<h) :
    lowerSum B b h=0 := by
  apply sum_eq_zero
  intro p _
  rw [lower,if_neg]
  unfold weightAt
  have bound := opposite_dist p B
  omega

abbrev volumeOf {a} (B : Fin (a+1) → Bool) (b d : ℕ) :=
  let xs := List.ofFn B ++ List.replicate (b+1) false
  WangEight.Original.volume xs.length 4 d (asWord xs)

/-- Compare two literal balls at equal total length. The reference C may be
any short core, in particular the positive block of the sorted center. All
end corrections now reduce to the actual rank-four and rank-two prefix counts.
The only unsimplified interior expression is the difference of polynomial sums. -/
theorem comparison_boundary {a b c e} (B : Fin (a+1) → Bool) (C : Fin (c+1) → Bool) (d : ℕ)
    (len : a+1+(b+1)=c+1+(e+1)) (proper : 2*d<a+1+(b+1)) (short : c+1≤d)
    (low : ∀ p : Word (a+1), jumps p ≤ 3 → hammingDist p (ListSplit.bits B) ≤ d+1)
    (zero : ∀ p : Word (a+1), jumps p=0 → p 0=0 → hammingDist p (ListSplit.bits B) ≤ d) :
    let n := a+1+(b+1)
    let core := ListSplit.bits B
    4*((volumeOf C e d:ℤ)-volumeOf B b d) =
      (∑ h ∈ heights n d, (polynomialSum core b h - polynomialSum (ListSplit.bits C) e h)) +
      4*(∑ h ∈ heights n d, ((boundaryCount core 4 h:ℤ) - (b+1:ℕ)*(boundaryCount core 2 h:ℤ))) := by
  let n := a+1+(b+1)
  let core := ListSplit.bits B
  let ref := ListSplit.bits C
  have refEq := ordinary_volume_partition (b:=e) C d (by omega)
  have bEq := ordinary_volume_partition (b:=b) B d proper
  change 4*(volumeOf B b d:ℤ) + (∑ h ∈ heights n d, polynomialSum core b h) +
    2*(∑ h ∈ heights n d, lowerSum core b h) = 2*((eligible n 4).card:ℤ) at bEq
  change 4*(volumeOf C e d:ℤ) + (∑ h ∈ heights (c+1+(e+1)) d, polynomialSum ref e h) +
    2*(∑ h ∈ heights (c+1+(e+1)) d, lowerSum ref e h) = 2*((eligible (c+1+(e+1)) 4).card:ℤ) at refEq
  rw [← len] at refEq
  have lowerRef : (∑ h ∈ heights n d, lowerSum ref e h) = 0 := by
    apply sum_eq_zero
    intro h hh
    exact lowerSum_short _ _ _ (lt_of_le_of_lt short (mem_Ioo.mp hh).1)
  have lowerB : (∑ h ∈ heights n d, lowerSum core b h) = 2*
      (∑ h ∈ heights n d, ((boundaryCount core 4 h:ℤ) - (b+1:ℕ)*(boundaryCount core 2 h:ℤ))) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro h hh
    have step := (mem_Ioo.mp hh).1
    rw [lowerSum_boundary _ _ _ (fun p hp => (low p hp).trans (by omega))
      (fun p hp h0 => (zero p hp h0).trans_lt step)]
    ring
  rw [lowerRef] at refEq
  rw [lowerB] at bEq
  dsimp only
  rw [sum_sub_distrib]
  dsimp only [core,ref,n] at refEq bEq
  linarith

end WangSorting.SecondBoundary.LowerClassification
