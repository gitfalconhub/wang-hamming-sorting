import WangSorting.SecondBoundary.DirectedTail

namespace WangSorting.SecondBoundary.TwoChangeTail

open Finset WangEight.Words _root_.WangSorting.SecondBoundary.WordBridge _root_.WangSorting.SecondBoundary.DirectedTail

private abbrev addBit {b} (u : Fin 2) (s : Word b) : Word (b+1) :=
  Fin.cons (α := fun _ => Fin 2) u s

def diff (u v : Fin 2) : ℕ := if u ≠ v then 1 else 0

private theorem cons_jumps {b} (u : Fin 2) (s : Word (b+1)) :
    jumps (addBit u s)=diff u (s 0)+jumps s := by
  simp only [jumps,card_filter,Fin.sum_univ_succ]
  congr 1

private theorem cons_weight {b} (u : Fin 2) (s : Word b) :
    hammingDist (addBit u s) (fun _ => 0) = diff u 0 + hammingDist s (fun _ => 0) := by
  simp only [hammingDist,card_filter,Fin.sum_univ_succ]
  congr 1

/-- Tail length is b+1. Both changes at the prescribed sentinel edges count. -/
def pathCost {b} (u v : Fin 2) (s : Word (b+1)) : ℕ :=
  diff u (s 0) + jumps s + diff (s (Fin.last b)) v

def pathCount (b budget : ℕ) (u v : Fin 2) (q : ℕ) : ℕ :=
  (univ.filter (fun s : Word (b+1) => pathCost u v s ≤ budget ∧
    hammingDist s (fun _ => 0) = q)).card

theorem pathCost_cons {b} (u v z : Fin 2) (s : Word (b+1)) :
    pathCost u v (addBit z s) = diff u z + pathCost z v s := by
  unfold pathCost
  rw [cons_jumps]
  change diff u z+(diff z (s 0)+jumps s)+diff (s (Fin.last b)) v = _
  omega

/-- All budgets, both endpoint conditions and all weights. Impossible branches
are explicitly zero, including at zero remaining weight or zero remaining budget. -/
theorem pathCount_cons (b budget : ℕ) (u v : Fin 2) (q : ℕ) :
    pathCount (b+1) budget u v q =
      (if diff u 0 ≤ budget then pathCount b (budget-diff u 0) 0 v q else 0) +
      (if 1 ≤ q ∧ diff u 1 ≤ budget then pathCount b (budget-diff u 1) 1 v (q-1) else 0) := by
  rw [pathCount,card_filter,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin ((b+1)+1) => Fin 2)),
    Fintype.sum_prod_type,Fin.sum_univ_two]
  congr 1
  · change (∑ s : Word (b+1), if pathCost u v (addBit 0 s) ≤ budget ∧
        hammingDist (addBit 0 s) (fun _ => 0) = q then 1 else 0) = _
    simp only [pathCost_cons,cons_weight,show diff 0 0=0 by decide,zero_add]
    by_cases fee : diff u 0 ≤ budget
    · rw [if_pos fee,pathCount,card_filter]
      apply sum_congr rfl
      intro s _
      split_ifs <;> omega
    · rw [if_neg fee]
      apply sum_eq_zero
      intro s _
      exact if_neg (by omega)
  · change (∑ s : Word (b+1), if pathCost u v (addBit 1 s) ≤ budget ∧
        hammingDist (addBit 1 s) (fun _ => 0) = q then 1 else 0) = _
    simp only [pathCost_cons,cons_weight,show diff 1 0=1 by decide]
    by_cases fee : 1 ≤ q ∧ diff u 1 ≤ budget
    · rw [if_pos fee,pathCount,card_filter]
      apply sum_congr rfl
      intro s _
      split_ifs <;> omega
    · rw [if_neg fee]
      apply sum_eq_zero
      intro s _
      exact if_neg (by omega)

/-- Identify a row of the recurrence with the tail words of the original cutoff. -/
theorem suffixCount_path {a b} (p B : Word (a+1)) (k q : ℕ) (ok : jumps p ≤ k) :
    suffixCount p B b k (hammingDist p B+q) =
      pathCount b (k-jumps p) (p (Fin.last a)) (p 0) q := by
  unfold suffixCount pathCount
  apply congrArg Finset.card
  apply filter_congr
  intro s _
  simp only [Nat.add_right_inj]
  unfold budget pathCost
  change jumps p+jumps s+diff (p (Fin.last a)) (s 0)+diff (s (Fin.last b)) (p 0) ≤ k ∧ _ ↔ _
  omega

private def altern : Word 4 := ![0,1,0,1]

private theorem altern_jumps : jumps altern=3 := by decide

private def hits {a b} (p : Word (a+1)) (s : Word (b+1)) (q : ℕ) : ℕ :=
  if budget p s ≤ 4 ∧ hammingDist s (fun _ => 0) = q then 1 else 0

private theorem row_sum {a b} (p B : Word (a+1)) (q : ℕ) :
    suffixCount p B b 4 (hammingDist p B+q) = ∑ s : Word (b+1), hits p s q := by
  simp only [suffixCount,card_filter,hits,Nat.add_right_inj]

private theorem recurrence {a b} (p B : Word (a+1)) (q : ℕ)
    (two : jumps p=2) (head : p 0=0) (last : p (Fin.last a)=0) :
    suffixCount p B (b+1) 4 (hammingDist p B+(q+1)) =
    suffixCount p B b 4 (hammingDist p B+(q+1)) +
    suffixCount altern altern b 4 (hammingDist altern altern+q) := by
  rw [row_sum,row_sum,row_sum,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin ((b+1)+1) => Fin 2)),
    Fintype.sum_prod_type,Fin.sum_univ_two]
  have step (u : Fin 2) (s : Word (b+1)) :
      budget p (addBit u s) = jumps p + diff (p (Fin.last a)) u +
        jumps s + diff u (s 0) + diff (s (Fin.last b)) (p 0) := by
    unfold budget
    rw [cons_jumps]
    change jumps p+(diff u (s 0)+jumps s)+diff (p (Fin.last a)) u+
      diff (s (Fin.last b)) (p 0) = _
    omega
  congr 1
  · apply sum_congr rfl
    intro s _
    change hits p (addBit 0 s) (q+1) = hits p s (q+1)
    have eq : budget p (addBit 0 s) = budget p s := by
      rw [step]
      change _ = jumps p + jumps s + diff (p (Fin.last a)) (s 0) + diff (s (Fin.last b)) (p 0)
      simp [last,diff]
    simp [hits,eq,cons_weight,diff]
  · apply sum_congr rfl
    intro s _
    change hits p (addBit 1 s) (q+1) = hits altern s q
    have eq : budget p (addBit 1 s) = budget altern s := by
      rw [step,two,head,last]
      change _ = jumps altern + jumps s + diff (altern (Fin.last 3)) (s 0) + diff (s (Fin.last b)) (altern 0)
      rw [altern_jumps]
      rfl
    simp only [hits,eq,cons_weight,show diff 1 0=1 by decide]
    split_ifs <;> omega

private theorem too_heavy {a b} (p B : Word (a+1)) (q : ℕ) (above : b+1<q) :
    suffixCount p B b 4 (hammingDist p B+q)=0 := by
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro s _ h
  have weight := opposite_dist s (fun _ => 0)
  omega

/-- At positive weight, a two-change prefix with two zero endpoints admits
one word for each possible start of the contiguous block of tail ones. -/
theorem zero_ended {a b} (p B : Word (a+1)) (q : ℕ) (pos : 0<q) (fits : q≤b+1)
    (two : jumps p=2) (head : p 0=0) (last : p (Fin.last a)=0) :
    suffixCount p B b 4 (hammingDist p B+q) = b+2-q := by
  induction b generalizing q with
  | zero =>
    have eq : q=1 := by omega
    subst q
    rw [row_sum,←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin 1 => Fin 2)),Fintype.sum_prod_type,
      Fin.sum_univ_two]
    have each (u : Fin 2) (v : Word 0) : hits p (addBit u v) 1 = if u=1 then 1 else 0 := by
      unfold hits budget
      rw [two,head,last,cons_weight]
      change (if 2+jumps (addBit u v)+diff 0 u+diff u 0 ≤ 4 ∧
        diff u 0 + hammingDist v (fun _ => 0)=1 then 1 else 0) = _
      fin_cases u <;> simp [jumps,hammingDist,diff]
    change (∑ v : Word 0, hits p (addBit 0 v) 1) + (∑ v : Word 0, hits p (addBit 1 v) 1) = _
    simp [each]
  | succ b ih =>
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q≠0)
    rw [recurrence _ _ v two head last,three_change_count _ _ v (by omega) altern_jumps]
    by_cases small : v+1≤b+1
    · rw [ih (v+1) (by omega) small]
      omega
    · rw [too_heavy _ _ _ (by omega)]
      omega

/-- Complementing the two-change path gives s+1 words for a prefix with
two one endpoints, as long as the opposite tail has positive weight. -/
theorem one_ended {a b} (p B : Word (a+1)) (q : ℕ) (mixed : q<b+1)
    (two : jumps p=2) (head : p 0=1) (last : p (Fin.last a)=1) :
    suffixCount p B b 4 (hammingDist p B+q) = q+1 := by
  rw [complement_weight p B 4 q mixed.le,zero_ended _ _ _ (by omega) (by omega)]
  · omega
  · rwa [opposite_jumps]
  · simp [opposite,mapBits,head]
  · simp [opposite,mapBits,last]

end WangSorting.SecondBoundary.TwoChangeTail
