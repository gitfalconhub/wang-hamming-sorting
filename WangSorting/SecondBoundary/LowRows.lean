import WangSorting.SecondBoundary.TwoChangeTail
import WangSorting.SecondBoundary.LiteralSuffix
import WangSorting.SecondBoundary.ListSplit

namespace WangSorting.SecondBoundary.LowRows

open Finset WangEight.Words _root_.WangSorting.SecondBoundary.WordBridge _root_.WangSorting.SecondBoundary.LiteralSuffix
open _root_.WangSorting.SecondBoundary.DirectedTail _root_.WangSorting.SecondBoundary.TwoChangeTail

private theorem at_constant_weight (b budget : ℕ) (u v bit : Fin 2) (hb : 2 ≤ budget) :
    pathCount b budget u v (if bit = 0 then 0 else b+1) = 1 := by
  let c : Word (b+1) := fun _ => bit
  have fits : pathCost u v c ≤ budget := by
    have a : diff u bit ≤ 1 := by unfold diff; split <;> omega
    have z : diff bit v ≤ 1 := by unfold diff; split <;> omega
    simp only [pathCost,c,jumps,ne_eq,not_true_eq_false,filter_false,card_empty,Nat.add_zero]
    omega
  have only (s : Word (b+1)) :
      hammingDist s (fun _ => 0) = (if bit=0 then 0 else b+1) ↔ s=c := by
    fin_cases bit
    · simp [c]
    · have law := opposite_dist s (fun _ => 0)
      constructor
      · intro hw
        simp at hw
        have flip : opposite s = (fun _ => 0) := hammingDist_eq_zero.mp (by omega)
        have eq := congrArg opposite flip
        exact (mapBits_involutive (fun _ => true) s).symm.trans eq
      · rintro rfl
        simp [c,hammingDist]
  unfold pathCount
  have singleton : (univ.filter fun s : Word (b+1) => pathCost u v s ≤ budget ∧
      hammingDist s (fun _ => 0) = (if bit=0 then 0 else b+1)) = {c} := by
    ext s
    simp only [mem_filter,mem_univ,true_and,only,mem_singleton]
    exact ⟨(·.2),fun hs => ⟨hs ▸ fits,hs⟩⟩
  rw [singleton,card_singleton]

private theorem budget_two_ones (b q : ℕ) (hq : q<b+1) : pathCount b 2 1 1 q=q+1 := by
  let p : Word 3 := ![1,0,1]
  have jp : jumps p=2 := by decide
  have h := one_ended p p q hq jp (by rfl) (by rfl)
  rw [suffixCount_path _ _ _ _ (by omega),jp] at h
  exact h

/-- A path from 0 back to 1 with at most three changes has the same mixed
count for every word length, including its two constant-tail endpoints. -/
theorem budget_three_up (b q : ℕ) (hq : q ≤ b+1) :
    pathCount b 3 0 1 q = 1+q*(b+1-q) := by
  by_cases z : q=0
  · subst q
    simpa using at_constant_weight b 3 0 1 0 (by decide)
  by_cases full : q=b+1
  · subst q
    simpa using at_constant_weight b 3 0 1 1 (by decide)
  induction b generalizing q with
  | zero => omega
  | succ b ih =>
    rw [pathCount_cons]
    simp only [show diff 0 0=0 by decide,show diff 0 1=1 by decide,Nat.sub_zero,
      Nat.zero_le,if_true,show 1≤q ∧ 1≤3 by omega]
    rw [budget_two_ones _ _ (by omega)]
    have prev : pathCount b 3 0 1 q = 1+q*(b+1-q) := by
      by_cases eq : q=b+1
      · subst q; simpa using at_constant_weight b 3 0 1 1 (by decide)
      · exact ih q (by omega) z eq
    rw [prev,show b+1+1-q=(b+1-q)+1 by omega,Nat.mul_add,Nat.mul_one]
    simp only [and_self,if_true]
    omega

theorem budget_three_down (b q : ℕ) (hq : q ≤ b+1) :
    pathCount b 3 1 0 q = 1+q*(b+1-q) := by
  let p : Word 2 := ![0,1]
  have jp : jumps p=1 := by decide
  have h := complement_weight p p 4 q hq
  rw [suffixCount_path _ _ _ _ (by omega),suffixCount_path _ _ _ _ (by rw [opposite_jumps]; omega),
    opposite_jumps,jp] at h
  change pathCount b 3 1 0 q = pathCount b 3 0 1 (b+1-q) at h
  rw [h,budget_three_up _ _ (by omega),show b+1-(b+1-q)=q by omega,Nat.mul_comm]

/-- With both endpoints zero and four available changes, a positive-weight
tail can have one or two runs of ones. -/
theorem budget_four_zero (b q : ℕ) (pos : 0<q) (hq : q≤b+1) :
    pathCount b 4 0 0 q = (b+1-q)+1 + (q-1)*(b+2-q).choose 2 := by
  by_cases full : q=b+1
  · subst q
    simpa [show b+2-(b+1)=1 by omega] using at_constant_weight b 4 0 0 1 (by decide)
  induction b generalizing q with
  | zero => omega
  | succ b ih =>
    rw [pathCount_cons]
    simp only [show diff 0 0=0 by decide,show diff 0 1=1 by decide,Nat.sub_zero,
      Nat.zero_le,if_true,show 1≤q ∧ 1≤4 by omega]
    rw [budget_three_down _ _ (by omega)]
    have prev : pathCount b 4 0 0 q = (b+1-q)+1 + (q-1)*(b+2-q).choose 2 := by
      by_cases eq : q=b+1
      · subst q
        simpa [show b+2-(b+1)=1 by omega] using at_constant_weight b 4 0 0 1 (by decide)
      · exact ih q pos (by omega) eq
    rw [prev,show b+1+2-q=(b+2-q)+1 by omega,
      show ((b+2-q)+1).choose 2 = (b+2-q)+(b+2-q).choose 2 by
        rw [Nat.choose_succ_succ,Nat.choose_one_right],
      show b+1-(q-1)=b+2-q by omega,show b+1+1-q=b+1-q+1 by omega]
    simp only [and_self,if_true]
    ring

/-- The one-change row on actual cutoff-four words, in both orientations. -/
theorem one_change_suffix {a b} (p B : Word (a+1)) (q : ℕ) (fits : q≤b+1)
    (one : jumps p=1) :
    suffixCount p B b 4 (hammingDist p B+q) = 1+q*(b+1-q) := by
  rw [suffixCount_path _ _ _ _ (by omega),one]
  have even := WangEight.Normalization.circular_is_even p
  rw [WangEight.Normalization.circular_eq_jumps,one] at even
  have ne : p (Fin.last a) ≠ p 0 := by
    intro h
    simp [h] at even
  have left := (p 0).isLt
  have right := (p (Fin.last a)).isLt
  by_cases h : p 0=0
  · rw [h,show p (Fin.last a)=1 by omega]
    exact budget_three_down _ _ fits
  · rw [show p 0=1 by omega,show p (Fin.last a)=0 by omega]
    exact budget_three_up _ _ fits

theorem constant_zero_suffix {a b} (B : Word (a+1)) (q : ℕ) (pos : 0<q) (fits : q≤b+1) :
    let p : Word (a+1) := fun _ => 0
    suffixCount p B b 4 (hammingDist p B+q) = (b+1-q)+1+(q-1)*(b+2-q).choose 2 := by
  dsimp only
  rw [suffixCount_path _ _ _ _ (by simp [jumps])]
  simpa only [jumps,ne_eq,not_true_eq_false,filter_false,card_empty,Nat.sub_zero] using
    budget_four_zero b q pos fits

theorem constant_one_suffix {a b} (B : Word (a+1)) (q : ℕ) (mixed : q<b+1) :
    let p : Word (a+1) := fun _ => 1
    suffixCount p B b 4 (hammingDist p B+q) = q+1+(b-q)*(q+1).choose 2 := by
  dsimp only
  rw [complement_weight _ _ 4 q mixed.le]
  change suffixCount (fun _ => 0) B b 4 (hammingDist (fun _ => 0) B+(b+1-q)) = _
  rw [constant_zero_suffix _ _ (by omega) (by omega)]
  rw [show b+1-(b+1-q)=q by omega,show b+2-(b+1-q)=q+1 by omega,
    show b+1-q-1=b-q by omega]

/-- The entire table at interior suffix weights, indexed by the number of
linear prefix changes and the first prefix bit. -/
def mixedCount (rank : ℕ) (first : Fin 2) (M q : ℕ) : ℕ :=
  match rank with
  | 0 => if first=0 then M-q+1+(q-1)*(M+1-q).choose 2
         else q+1+(M-q-1)*(q+1).choose 2
  | 1 => 1+q*(M-q)
  | 2 => if first=0 then M+1-q else q+1
  | 3 => 1
  | _ => 0

theorem mixed_table {a b} (p B : Word (a+1)) (q : ℕ) (pos : 0<q) (mixed : q<b+1) :
    suffixCount p B b 4 (hammingDist p B+q) = mixedCount (jumps p) (p 0) (b+1) q := by
  rcases eq_or_ne (jumps p) 0 with zero | nz
  · have neighbor : ∀ i : Fin a, p i.castSucc = p i.succ := by
      simpa [jumps,card_eq_zero,filter_eq_empty_iff] using zero
    have flat : p = fun _ => p 0 := by
      funext i
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih => exact (neighbor i).symm.trans ih
    by_cases h : p 0=0
    · have hp : p = fun _ => 0 := flat.trans (by rw [h])
      rw [zero,h,hp]
      exact constant_zero_suffix _ _ pos mixed.le
    · have h1 : p 0=1 := by have := (p 0).isLt; omega
      have hp : p = fun _ => 1 := flat.trans (by rw [h1])
      rw [zero,h1,hp]
      simpa [mixedCount,show b+1-q-1=b-q by omega] using constant_one_suffix B q mixed
  by_cases one : jumps p=1
  · rw [one]
    exact one_change_suffix p B q mixed.le one
  by_cases two : jumps p=2
  · have even := WangEight.Normalization.circular_is_even p
    rw [WangEight.Normalization.circular_eq_jumps,two] at even
    have same : p (Fin.last a)=p 0 := by
      by_contra h
      simp [h] at even
    rw [two]
    by_cases h : p 0=0
    · simpa [mixedCount,h] using zero_ended p B q pos mixed.le two h (same.trans h)
    · have h1 : p 0=1 := by have := (p 0).isLt; omega
      simpa [mixedCount,h] using one_ended p B q mixed two h1 (same.trans h1)
  by_cases three : jumps p=3
  · rw [three]
    exact three_change_count p B q mixed.le three
  have high : 4≤jumps p := by omega
  have rhs : mixedCount (jumps p) (p 0) (b+1) q = 0 := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le high
    rw [hk,Nat.add_comm]
    rfl
  rw [rhs]
  by_cases four : jumps p=4
  · rw [saturated_suffix_count _ _ _ four,if_neg]
    rintro ⟨_,H⟩
    split at H <;> omega
  · unfold suffixCount
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    rintro s _ ⟨hs,_⟩
    unfold budget at hs
    omega

/-- Every original cutoff-four suffix count at any shell height. At a pure
weight only one word is available. The upper pure weight uses the complementary
prefix so the same endpoint budget can be reused. -/
theorem all_heights_table {a b} (p B : Word (a+1)) (h : ℕ) :
    let A := hammingDist p B
    let q := h-A
    suffixCount p B b 4 h =
      if h<A ∨ b+1<q then 0 else
      if q=0 then (if budget p (fun _ : Fin (b+1) => 0) ≤ 4 then 1 else 0) else
      if q=b+1 then (if budget (opposite p) (fun _ : Fin (b+1) => 0) ≤ 4 then 1 else 0) else
      mixedCount (jumps p) (p 0) (b+1) q := by
  dsimp only
  split
  next bad =>
    rcases bad with below | above
    · exact suffix_count_below _ _ _ _ _ below
    · unfold suffixCount
      apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      rintro s _ ⟨_,dist⟩
      have H := opposite_dist s (fun _ => 0)
      omega
  next good =>
    have range : hammingDist p B ≤ h := by omega
    split
    next z =>
      rw [show h=hammingDist p B by omega]
      apply suffix_count_at_zero
    next pos =>
      split
      next top =>
        rw [show h=hammingDist p B+(b+1) by omega,complement_weight _ _ 4 _ le_rfl,
          Nat.sub_self]
        apply suffix_count_at_zero
      next interior =>
        have table := mixed_table (b:=b) p B (h-hammingDist p B) (by omega) (by omega)
        rwa [show hammingDist p B+(h-hammingDist p B)=h by omega] at table

/-- A numerical row for each prefix and target height, including both
constant-suffix endpoints. No tail-word enumeration occurs on the right. -/
def tableEntry {a} (p B : Word (a+1)) (b h : ℕ) : ℕ :=
  let A := hammingDist p B
  let q := h-A
  if h<A ∨ b+1<q then 0 else
  if q=0 then (if budget p (fun _ : Fin (b+1) => 0) ≤ 4 then 1 else 0) else
  if q=b+1 then (if budget (opposite p) (fun _ : Fin (b+1) => 0) ≤ 4 then 1 else 0) else
  mixedCount (jumps p) (p 0) (b+1) q

theorem ordinary_shell_as_table {a b} (B : Fin (a+1) → Bool) (h : ℕ) :
    shell 4 h (asWord (List.ofFn B ++ List.replicate (b+1) false)) =
      ∑ p : Word (a+1), tableEntry p (ListSplit.bits B) b h := by
  rw [ListSplit.append_zero_shell _ _ _ (by decide)]
  exact sum_congr rfl (fun p _ => all_heights_table p _ _)

end WangSorting.SecondBoundary.LowRows
