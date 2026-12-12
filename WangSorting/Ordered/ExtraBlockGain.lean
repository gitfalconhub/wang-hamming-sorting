import WangSorting.Ordered.ExtraBlockLedger

namespace WangSorting.ExtraBlockGain

open Finset WangEight.Words LongRun ExtraBlockLedger
open SecondBoundary.WordBridge SecondBoundary.ListSplit SecondBoundary.LowerClassification
open SecondBoundary.MarkedPrefixes SecondBoundary.TripleSorting SecondBoundary.Growth
open SecondBoundary.Combined SecondBoundary.WindowCounts

def windows {a} (B : Fin (a+1) → Bool) (n d : ℕ) (M : ℤ) :=
  ∑ h ∈ heights n d,
    (M * cardAt (bits B) 2 h (·=0)
      + (M+2) * cardAt (bits B) 2 (h+1) (·=0)
      + (M+3) * cardAt (bits B) 2 (h+2) (·=0))

def rankThree {a} (B : Fin (a+1) → Bool) (n d : ℕ) :=
  ∑ h ∈ heights n d,
    (cardAt (bits B) 3 (h+1) (fun _ => True) + cardAt (bits B) 3 (h+2) (fun _ => True))

def credits {a} (B : Fin (a+1) → Bool) (n d : ℕ) (M : ℤ) :=
  ∑ h ∈ heights n d,
    (cardAt (bits B) 2 (h+2) (·≠0) + M * cardAt (bits B) 1 (h+1) (fun _ => True))

theorem decomposition {a} (B : Fin (a+1) → Bool) (p d b : ℕ)
    (pos : 0 < (List.ofFn B).count true) (short : (List.ofFn B).count true ≤ d)
    (len : a+1 ≤ d+p+1) (many : 2*p ≤ jumps (bits B)+2)
    (proper : 2*d<a+1+(b+1)) :
    let n := a+1+(b+1)
    gap (List.ofFn B ++ List.replicate (b+1) false) 4 d =
      4*((n-2*d-1:ℕ):ℤ)*count101 (List.ofFn B) + (literal B n d 4).card
      - windows B n d (b+1:ℕ) - rankThree B n d + credits B n d (b+1:ℕ) := by
  generalize wt : (List.ofFn B).count true=t at pos short
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have le : w≤a := by
    have := List.count_le_length (l:=List.ofFn B) (a:=true)
    simp only [List.length_ofFn] at this
    omega
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le le
  have signed := signed_gap B p d b wt short len many proper
  dsimp only at signed ⊢
  rw [signed]
  let n := w+z+1+(b+1)
  have slab : ∑ h ∈ heights n d, cardAt (bits B) 4 h (·=0) =
      ((literal B n d 4).card:ℤ) := by
    change ∑ h ∈ heights n d, (boundaryCount (bits B) 4 h:ℤ) = _
    rw [← Nat.cast_sum, four_change_slab]
  simp only [line,windows,rankThree,credits,sum_add_distrib,sum_sub_distrib]
  unfold n at slab
  rw [slab]
  ring

theorem old_credits {a} (B : Fin (a+1) → Bool) (p d n : ℕ) (M : ℤ)
    (len : a+1 ≤ d+p) (many : 2*p ≤ jumps (bits B)+2) :
    credits B n d M = 0 := by
  apply sum_eq_zero
  intro h hh
  have lo := (mem_Ioo.mp hh).1
  have hi (y : Word (a+1)) :
      (jumps y=2 → hammingDist y (bits B) ≠ h+2) ∧
      (jumps y=1 → hammingDist y (bits B) ≠ h+1) := by
    have var := Flips.jumps_le_add_twice_distance (bits B) (opposite y)
    rw [← WangEight.Original.jumps_eq,← WangEight.Original.jumps_eq,opposite_jumps,
      hammingDist_comm] at var
    have total := opposite_dist y (bits B)
    omega
  have two : cardAt (bits B) 2 (h+2) (·≠0) = 0 := by
    simp only [cardAt,Nat.cast_eq_zero,card_eq_zero,filter_eq_empty_iff]
    exact fun y _ c => (hi y).1 c.1 c.2.2
  have one : cardAt (bits B) 1 (h+1) (fun _ => True) = 0 := by
    simp only [cardAt,Nat.cast_eq_zero,card_eq_zero,filter_eq_empty_iff]
    exact fun y _ c => (hi y).2 c.1 c.2.2
  rw [two,one,mul_zero,add_zero]

set_option maxHeartbeats 1200000 in
/-- A direct lower bound for ordinary-word growth at cutoff four. The only
remaining losses are the net window cost and the new three-change row. -/
theorem gain_lower {l r} (B : Marked l r) (p d b m : ℕ)
    (pos : 0 < (oldBits B).count true)
    (short : (newBits B B.2.1).count true ≤ d)
    (len : l+(r+1) ≤ d+p)
    (oldMany : 2*p ≤ jumps (bits (@pack l r B))+2)
    (newMany : 2*p ≤ jumps (bits (@packTwo l r B B.2.1))+2)
    (width : l+(r+1)+(b+1)=2*d+1+m) :
    let n := l+(r+1)+(b+1)
    let T := (count101 (oldBits B):ℤ)
    let T' := (count101 (newBits B B.2.1):ℤ)
    4*T'+4*(m:ℤ)*(T'-T) -
      (windows (@packTwo l r B B.2.1) (n+1) d (b+1:ℕ) - windows (@pack l r B) n d (b+1:ℕ))
      - rankThree (@packTwo l r B B.2.1) (n+1) d ≤
    newGap B (b+1) d - oldGap B (b+1) d := by
  let n := l+(r+1)+(b+1)
  have rel : l+r+1+1+(b+1)=n+1 := by unfold n; omega
  have more : (oldBits B).count true ≤ (newBits B B.2.1).count true := by
    simp only [oldBits,newBits,List.count_append,List.count_cons,List.count_nil]
    omega
  have old := decomposition (a:=l+r) (@pack l r B) p d b
    (by rwa [ofFn_pack]) (by rw [ofFn_pack]; omega) (by omega) oldMany (by omega)
  have new := decomposition (a:=l+r+1) (@packTwo l r B B.2.1) p d b
    (by rw [ofFn_packTwo]; omega) (by rwa [ofFn_packTwo]) (by omega) newMany (by omega)
  dsimp only at old new ⊢
  rw [ofFn_pack,old_credits _ p d _ _ len oldMany,
    show l+r+1+(b+1)-2*d-1=m by omega,show l+r+1+(b+1)=n by rfl] at old
  rw [ofFn_packTwo,rel,show n+1-2*d-1=m+1 by unfold n; omega,Nat.cast_add,Nat.cast_one] at new
  have mono := saturated_literal_mono B n d 4
  have rc : 0 ≤ rankThree (@pack l r B) n d := by
    unfold rankThree cardAt
    apply sum_nonneg; intro h _; positivity
  have cr : 0 ≤ credits (@packTwo l r B B.2.1) (n+1) d (b+1:ℕ) := by
    unfold credits cardAt
    apply sum_nonneg; intro h _; positivity
  have mc : ((literal (@pack l r B) n d 4).card:ℤ) ≤ (literal (@packTwo l r B B.2.1) (n+1) d 4).card :=
    by exact_mod_cast mono
  unfold oldGap newGap
  rw [old,new]
  unfold n at *
  linarith only [mc,rc,cr]

end WangSorting.ExtraBlockGain
