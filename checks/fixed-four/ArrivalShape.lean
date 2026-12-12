import ArcRanks

/-! Arrival levels read in chronological order from a path beginning
with an up-step satisfy the hypotheses of the sorted pair comparison. -/
namespace WangSorting.ArrivalShape

open Finset WangSorting.CrossingCount WangSorting.ArcRanks
set_option maxHeartbeats 1200000

/-- All steps in an interval containing no indexed descent are upward. -/
theorem rise_between (H : ℕ → ℤ) (n : ℕ) (s t : ℕ) (hst : s ≤ t) (ht : t ≤ n)
    (gap : ∀ k : Fin (downs H n).card,
      idx (downs H n) k < s ∨ t ≤ idx (downs H n) k) :
    H s ≤ H t := by
  induction t with
  | zero =>
    have e : s = 0 := by omega
    rw [e]
  | succ t ih =>
    by_cases e : s = t+1
    · rw [e]
    have up : isUp H t := by
      by_contra h
      have mem : t ∈ downs H n := mem_filter.mpr ⟨mem_range.mpr ht,h⟩
      have witness : t ∈ Set.range (idx (downs H n)) := by
        unfold idx
        rw [range_orderEmbOfFin]
        exact mem
      obtain ⟨k,hk⟩ := witness
      have g := gap k
      omega
    have prev := ih (by omega) (by omega) (by
      intro k
      have h := gap k
      omega)
    unfold isUp at up
    omega

/-- The first arrival is nonnegative, the last is at most the terminal
height, and consecutive arrivals can decrease by at most one. -/
theorem shape (H : ℕ → ℤ) (n : ℕ) (step : path H n) (hn : 1 ≤ n)
    (h0 : H 0 = 0) (h1 : H 1 = 1) (Y : ℕ → ℤ)
    (arr : ∀ i : Fin (downs H n).card, Y i.val = H (idx (downs H n) i+1)-H 0) :
    (0 < (downs H n).card → 0 ≤ Y 0) ∧
    (0 < (downs H n).card → Y ((downs H n).card-1) ≤ H n) ∧
    (∀ i, i+1 < (downs H n).card → Y i ≤ Y (i+1)+1) := by
  let I := downs H n
  have at_down : ∀ i : Fin I.card, idx I i < n ∧ H (idx I i+1) = H (idx I i)-1 := by
    intro i
    have mem : idx I i ∈ downs H n := orderEmbOfFin_mem _ _ _
    obtain ⟨u,v⟩ := mem_filter.mp mem
    exact ⟨mem_range.mp u,(step _ (mem_range.mp u)).resolve_left v⟩
  have hit : ∀ i : Fin I.card, Y i.val = H (idx I i+1)-H 0 := arr
  refine ⟨?_,?_,?_⟩
  · intro ha
    let i : Fin I.card := ⟨0,ha⟩
    have pos : 1 ≤ idx I i := by
      by_contra! h
      have e : idx I i = 0 := by omega
      have mem : idx I i ∈ downs H n := orderEmbOfFin_mem _ _ _
      rw [e] at mem
      have neg : H 1 = H 0 - 1 := (step 0 hn).resolve_left (mem_filter.mp mem).2
      omega
    have gap : H 1 ≤ H (idx I i) := by
      apply rise_between H n 1 (idx I i) pos (at_down i).1.le
      intro k
      right
      exact (idx I).monotone (show i ≤ k from Nat.zero_le _)
    change 0 ≤ Y i.val
    rw [hit i,(at_down i).2]
    omega
  · intro ha
    let i : Fin I.card := ⟨I.card-1,by change 0 < I.card at ha; omega⟩
    have gap : H (idx I i+1) ≤ H n := by
      apply rise_between H n (idx I i+1) n (at_down i).1 le_rfl
      intro k
      left
      have le : k ≤ i := by
        change k.val ≤ (downs H n).card-1
        omega
      exact Nat.lt_succ_of_le ((idx I).monotone le)
    change Y i.val ≤ H n
    rw [hit i,h0,sub_zero]
    exact gap
  · intro t ht
    change t+1 < I.card at ht
    let i : Fin I.card := ⟨t,by omega⟩
    let j : Fin I.card := ⟨t+1,ht⟩
    have ij : i < j := Nat.lt_succ_self t
    have gap : H (idx I i+1) ≤ H (idx I j) := by
      apply rise_between H n (idx I i+1) (idx I j)
        ((idx I).strictMono ij) (at_down j).1.le
      intro k
      by_cases e : k ≤ i
      · exact .inl (Nat.lt_succ_of_le ((idx I).monotone e))
      have f : j ≤ k := by
        change t+1 ≤ k.val
        change ¬ k.val ≤ t at e
        omega
      exact .inr ((idx I).monotone f)
    change Y i.val ≤ Y j.val + 1
    rw [hit i,hit j,(at_down j).2]
    omega

end WangSorting.ArrivalShape
