import WangSorting.SecondBoundary.PolynomialPadding
import WangSorting.SecondBoundary.LowerClassification
import WangSorting.SecondBoundary.PolynomialSorting

namespace WangSorting.SecondBoundary.OrdinaryGap

open Finset WangEight.Words _root_.WangSorting.SecondBoundary.WordBridge _root_.WangSorting.SecondBoundary.ShellCorrections
open _root_.WangSorting.SecondBoundary.ListSplit _root_.WangSorting.SecondBoundary.PolynomialPadding _root_.WangSorting.SecondBoundary.LowerClassification
open _root_.WangSorting.SecondBoundary.TripleSorting
open _root_.WangSorting.SecondBoundary.PolynomialSorting

def groupedBits (w z : ℕ) : Fin (w+z+1) → Bool := fun i => decide (i.val < w+1)

theorem grouped_list (w z : ℕ) :
    List.ofFn (groupedBits w z) = List.replicate (w+1) true ++ List.replicate z false := by
  apply List.ext_getElem
  · simp; omega
  · intro i h₁ h₂
    rw [List.getElem_ofFn]
    by_cases H : i<w+1
    · rw [List.getElem_append_left (by simpa using H)]
      simp [groupedBits,H]
    · rw [List.getElem_append_right (by simp; omega)]
      simp [groupedBits,H]

theorem grouped_of_weight {w z} (B : Fin (w+z+1) → Bool)
    (weight : (List.ofFn B).count true=w+1) :
    sortedWord (List.ofFn B)=List.ofFn (groupedBits w z) := by
  have cnt (xs : List Bool) : xs.count true + xs.count false = xs.length := by
    induction xs with
    | nil => rfl
    | cons a xs ih => cases a <;> simp <;> omega
  have total := cnt (List.ofFn B)
  rw [List.length_ofFn,weight] at total
  rw [grouped_list,sortedWord,weight,show (List.ofFn B).count false=z by omega]

theorem grouped_short (w z b h : ℕ) :
    polynomialSum (bits (groupedBits w z)) b h =
      polynomialSum (bits (fun _ : Fin (w+1) => true)) (b+z) h := by
  have eq : bits (groupedBits w z) =
      (fun i : Fin (w+z+1) => if i.val<w+1 then (1:Fin 2) else 0) := by
    funext i
    by_cases hi : i.val<w+1 <;> simp [bits,groupedBits,hi]
  rw [eq]
  exact grouped_polynomialSum w z b h

theorem sorted_with_tail (xs : List Bool) (M : ℕ) :
    sortedWord (xs++List.replicate M false) = sortedWord xs++List.replicate M false := by
  simp [sortedWord,List.count_append,List.count_replicate,List.append_assoc]

theorem polynomial_difference {w z} (B : Fin (w+z+1) → Bool)
    (weight : (List.ofFn B).count true=w+1) (b h : ℕ) :
    polynomialSum (bits B) b h - polynomialSum (bits (groupedBits w z)) b h =
      16*(count101 (List.ofFn B):ℤ) := by
  have hit := listP_grouped (List.ofFn B) b h
  rwa [grouped_of_weight B weight,listP_ofFn,listP_ofFn] at hit

/-- Exact original sorting gap at every proper radius. All placement dependence
apart from the triple term is concentrated in the two lower endpoint sums. -/
theorem all_layers_gap {w z} (B : Fin (w+z+1) → Bool) (b d : ℕ)
    (weight : (List.ofFn B).count true=w+1) (proper : 2*d<w+z+1+(b+1)) :
    let n := w+z+1+(b+1)
    2*LongRun.gap (List.ofFn B ++ List.replicate (b+1) false) 4 d =
      8*((n-2*d-1:ℕ):ℤ)*count101 (List.ofFn B) +
      ∑ h ∈ heights n d, (lowerSum (bits B) b h - lowerSum (bits (groupedBits w z)) b h) := by
  dsimp only
  have old := ordinary_volume_partition B d (b:=b) proper
  have sorted := ordinary_volume_partition (groupedBits w z) d (b:=b) proper
  dsimp only at old sorted
  have per := sum_congr (s₁:=heights (w+z+1+(b+1)) d) rfl
    (fun h _ => polynomial_difference B weight b h)
  have hc : (heights (w+z+1+(b+1)) d).card = w+z+1+(b+1)-2*d-1 := by
    simp only [heights,Nat.card_Ioo]
    omega
  rw [sum_sub_distrib,sum_const,hc,nsmul_eq_mul] at per
  rw [LongRun.gap,sorted_with_tail,grouped_of_weight B weight,sum_sub_distrib]
  unfold LongRun.value
  linarith

theorem boundary_ball_identity {w z} (B : Fin (w+z+1) → Bool) (b d : ℕ)
    (weight : (List.ofFn B).count true=w+1) (proper : 2*d<w+z+1+(b+1)) (short : w+1≤d)
    (low : ∀ p : Word (w+z+1), jumps p≤3 → hammingDist p (bits B) ≤ d+1)
    (zero : ∀ p : Word (w+z+1), jumps p=0 → p 0=0 → hammingDist p (bits B) ≤ d) :
    let n := w+z+1+(b+1)
    (volumeOf (fun _ : Fin (w+1) => true) (b+z) d:ℤ) - volumeOf B b d =
      4*((n-2*d-1:ℕ):ℤ)*count101 (List.ofFn B) +
      ∑ h ∈ heights n d, ((boundaryCount (bits B) 4 h:ℤ)-(b+1:ℕ)*(boundaryCount (bits B) 2 h:ℤ)) := by
  dsimp only
  have hh := comparison_boundary B (fun _ : Fin (w+1) => true) d
    (b:=b) (e:=b+z) (by omega) proper short low zero
  dsimp only at hh
  have diff (h : ℕ) : polynomialSum (bits B) b h -
      polynomialSum (bits (fun _ : Fin (w+1) => true)) (b+z) h =
      16*(count101 (List.ofFn B):ℤ) := by rw [←grouped_short]; exact polynomial_difference B weight b h
  simp_rw [diff] at hh
  have card : (heights (w+z+1+(b+1)) d).card=w+z+1+(b+1)-2*d-1 := by
    simp only [heights,Nat.card_Ioo]
    omega
  rw [sum_const,card,nsmul_eq_mul] at hh
  linarith

/-- The ordinary sorting gap before simplifying the two endpoint counts.
All hypotheses are structural bounds on the original candidate prefixes. -/
theorem core_gap {a} (B : Fin (a+1) → Bool) (b d : ℕ)
    (positive : 0 < (List.ofFn B).count true) (short : (List.ofFn B).count true ≤ d)
    (proper : 2*d < a+1+(b+1))
    (low : ∀ p : Word (a+1), jumps p≤3 → hammingDist p (bits B)≤d+1)
    (zero : ∀ p : Word (a+1), jumps p=0 → p 0=0 → hammingDist p (bits B)≤d) :
    let n := a+1+(b+1)
    LongRun.gap (List.ofFn B ++ List.replicate (b+1) false) 4 d =
      4*((n-2*d-1:ℕ):ℤ)*count101 (List.ofFn B) +
      ∑ h ∈ heights n d, ((boundaryCount (bits B) 4 h:ℤ)-(b+1:ℕ)*(boundaryCount (bits B) 2 h:ℤ)) := by
  generalize wt : (List.ofFn B).count true = t at positive short
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t≠0)
  have bounds : w≤a := by have := List.count_le_length (l:=List.ofFn B) (a:=true); simp only [List.length_ofFn] at this; omega
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le bounds
  have result := boundary_ball_identity B b d wt proper short low zero
  have same : sortedWord (List.ofFn B ++ List.replicate (b+1) false) =
      List.ofFn (fun _ : Fin (w+1) => true) ++ List.replicate (b+z+1) false := by
    rw [sorted_with_tail,grouped_of_weight B wt,grouped_list,List.append_assoc]
    simp only [List.replicate_append_replicate,List.ofFn_const]
    rw [show z+(b+1)=b+z+1 by omega]
  dsimp only
  rw [LongRun.gap,same]
  exact result

end WangSorting.SecondBoundary.OrdinaryGap
