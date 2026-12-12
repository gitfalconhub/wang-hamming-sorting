import WangSorting.MarkedRuns

namespace WangSorting.ExtraBlockLedger

open Finset WangEight.Words LongRun
open SecondBoundary.WordBridge SecondBoundary.ListSplit SecondBoundary.OrdinaryGap
open SecondBoundary.ShellCorrections SecondBoundary.LowerClassification SecondBoundary.TripleSorting

-- These two elementary identities are private in WangSorting.MarkedRuns.
private theorem weight_is_distance {n} (B : Fin n → Bool) :
    hammingDist (fun _ => (0:Fin 2)) (bits B) = (List.ofFn B).count true := by
  have explicit {k} (x : Fin k → Bool) :
      hammingDist (fun _ => (0:Fin 2)) (bits x) = ∑ i, (if x i then 1 else 0 : ℕ) := by
    simp only [hammingDist,card_filter]
    apply sum_congr rfl
    intro i _
    cases h : x i <;> simp [bits,h]
  rw [explicit]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ]
    have tail := ih (fun i => B i.succ)
    rw [Fin.sum_univ_succ]
    cases B 0 <;> simp [tail]
    omega

private theorem flat_distance {a} (B : Fin (a+1) → Bool) (p : Word (a+1))
    (rank : jumps p=0) (first : p 0=0) :
    hammingDist p (bits B) = (List.ofFn B).count true := by
  have neighbor : ∀ i : Fin a, p i.castSucc=p i.succ := by
    simpa [jumps,card_eq_zero,filter_eq_empty_iff] using rank
  have constant : p=fun _ => 0 := by
    funext i
    induction i using Fin.induction with
    | zero => exact first
    | succ i ih => exact (neighbor i).symm.trans ih
  rw [constant,weight_is_distance]

/-- Bounds uniform in the original and doubled prefix. -/
theorem height_bounds {a} (B : Fin (a+1) → Bool) (p d : ℕ)
    (len : a+1 ≤ d+p+1) (many : 2*p ≤ jumps (bits B)+2) (y : Word (a+1)) :
    (jumps y ≤ 3 → hammingDist y (bits B) ≤ d+3) ∧
    (jumps y ≤ 1 → hammingDist y (bits B) ≤ d+2) := by
  have var := Flips.jumps_le_add_twice_distance (bits B) (opposite y)
  rw [← WangEight.Original.jumps_eq,← WangEight.Original.jumps_eq,opposite_jumps,
    hammingDist_comm] at var
  have total := opposite_dist y (bits B)
  omega

def indicator (r k v h : ℕ) (test : Prop) [Decidable test] : ℤ :=
  if r=k ∧ test ∧ v=h then 1 else 0

def term (r : ℕ) (u : Fin 2) (v h : ℕ) (M : ℤ) : ℤ :=
  indicator r 4 v h (u=0)
  - M * indicator r 2 v h (u=0)
  - (M+2) * indicator r 2 v (h+1) (u=0)
  - (M+3) * indicator r 2 v (h+2) (u=0)
  + indicator r 2 v (h+2) (u≠0)
  + M * indicator r 1 v (h+1) True
  - indicator r 3 v (h+1) True
  - indicator r 3 v (h+2) True

theorem exact_row {a} (B : Fin (a+1) → Bool) (p d b h : ℕ)
    (len : a+1 ≤ d+p+1) (many : 2*p ≤ jumps (bits B)+2)
    (short : (List.ofFn B).count true ≤ d) (middle : d<h) (y : Word (a+1)) :
    lower y b (weightAt y (bits B) h) =
    2 * term (jumps y) (y 0) (hammingDist y (bits B)) h (b+1:ℕ) := by
  obtain ⟨three,one⟩ := height_bounds B p d len many y
  have flat : jumps y=0 → y 0=0 → hammingDist y (bits B) ≤ d := by
    intro r f
    rwa [flat_distance B y r f]
  generalize hv : hammingDist y (bits B) = v at *
  unfold weightAt
  rw [hv]
  clear hv
  by_cases less : v < h
  · rw [lower,if_neg (by omega)]
    simp [term,indicator,show v≠h by omega,show v≠h+1 by omega,show v≠h+2 by omega]
  by_cases high : 4 ≤ jumps y ∧ h < v
  · rw [high_below _ _ _ (by omega) high.1]
    have hn : jumps y ≠ 2 := by omega
    simp [term,indicator,hn,show v≠h by omega,show jumps y ≠ 1 by omega,
      show jumps y ≠ 3 by omega]
  by_cases eq : v=h
  · subst v
    rw [sub_self,at_zero]
    generalize jr : jumps y = r at *
    generalize fu : y 0 = u at *
    by_cases z : u=0
    · have nz : r≠0 := by omega
      match r with
      | 0 => contradiction
      | 1 | 2 | 3 | 4 | k+5 => simp [term,indicator,atZero,z] <;> ring
    · simp [term,indicator,atZero,z]
  have ne : (h:ℤ)-v ≠ 0 := by omega
  simp only [lower, if_pos (show (h:ℤ)-v≤0 by omega),ne,false_and,if_false]
  generalize jr : jumps y = r at *
  generalize fu : y 0 = u at *
  have bound : r≤3 := by omega
  by_cases first : v=h+1
  · subst v
    rw [show (h:ℤ)-((h+1:ℕ):ℤ) = -1 by omega]
    by_cases z : u=0
    · have nz : 1 ≤ r := by omega
      interval_cases r <;> norm_num [term,indicator,poly,z] <;> ring
    · interval_cases r <;> norm_num [term,indicator,poly,z]
      ring
  · have next : v=h+2 := by omega
    have above : 2 ≤ r := by omega
    subst v
    rw [show (h:ℤ)-((h+2:ℕ):ℤ) = -2 by omega]
    by_cases z : u=0 <;> interval_cases r <;> norm_num [term,indicator,poly,z]
    ring

/-- Each count here is literally a cardinality of prefixes at one distance. -/
def cardAt {a} (B : Word (a+1)) (k h : ℕ) (test : Fin 2 → Prop) [DecidablePred test] : ℤ :=
  ((univ.filter fun y : Word (a+1) =>
    jumps y=k ∧ test (y 0) ∧ hammingDist y B=h).card:ℤ)

def line {a} (B : Word (a+1)) (h : ℕ) (M : ℤ) : ℤ :=
  cardAt B 4 h (·=0)
  - M * cardAt B 2 h (·=0)
  - (M+2) * cardAt B 2 (h+1) (·=0)
  - (M+3) * cardAt B 2 (h+2) (·=0)
  + cardAt B 2 (h+2) (·≠0)
  + M * cardAt B 1 (h+1) (fun _ => True)
  - cardAt B 3 (h+1) (fun _ => True)
  - cardAt B 3 (h+2) (fun _ => True)

theorem exact_shell {a} (B : Fin (a+1) → Bool) (p d b h : ℕ)
    (len : a+1 ≤ d+p+1) (many : 2*p ≤ jumps (bits B)+2)
    (short : (List.ofFn B).count true ≤ d) (middle : d<h) :
    lowerSum (bits B) b h = 2 * line (bits B) h (b+1:ℕ) := by
  unfold lowerSum
  rw [sum_congr rfl (fun y _ => exact_row B p d b h len many short middle y)]
  simp only [term,indicator,line,cardAt,← mul_sum,sum_sub_distrib,sum_add_distrib,
    ← Finset.sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem signed_gap {w z} (B : Fin (w+z+1) → Bool) (p d b : ℕ)
    (wt : (List.ofFn B).count true=w+1) (short : w+1 ≤ d)
    (len : w+z+1 ≤ d+p+1) (many : 2*p ≤ jumps (bits B)+2)
    (proper : 2*d<w+z+1+(b+1)) :
    let n := w+z+1+(b+1)
    gap (List.ofFn B ++ List.replicate (b+1) false) 4 d =
      4*((n-2*d-1:ℕ):ℤ)*count101 (List.ofFn B) +
      ∑ h ∈ heights n d, line (bits B) h (b+1:ℕ) := by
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
  have actual := sum_congr (s₁:=heights (w+z+1+(b+1)) d) rfl (fun h hh =>
    exact_shell B p d b h len many (by omega) (mem_Ioo.mp hh).1)
  rw [← mul_sum] at actual
  have empty : ∑ h ∈ heights (w+z+1+(b+1)) d, lowerSum (bits C) (b+z) h = 0 := by
    apply sum_eq_zero
    intro h hh
    exact lowerSum_short _ _ _ (lt_of_le_of_lt short (mem_Ioo.mp hh).1)
  rw [gap,same]
  unfold value
  dsimp only [C] at step ref empty
  linarith

end WangSorting.ExtraBlockLedger
