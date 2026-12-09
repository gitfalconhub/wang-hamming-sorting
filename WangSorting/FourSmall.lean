import WangSorting.WordBridge
import WangSorting.Theorem

namespace WangSorting.Four

/-- Score a chosen ordered sublist, keeping its alternating sum and number of chosen entries. -/
private def phase (b q : Int) : Nat → Int → List Int → Nat
  | m, s, [] => if m == 2 || m == 4 then score b q s else 0
  | m, s, x :: xs => if m == 4 then 0 else
    phase b q (m+1) (if m%2=0 then s-x else s+x) xs

/-- Sum the scores by recursively choosing each boundary or skipping it. When four
    boundaries are present the only remaining legal choice is to skip the suffix. -/
private def level (b q : Int) : List Int → Nat → Int → Nat
  | [], m, s => if m == 2 || m == 4 then score b q s else 0
  | x :: xs, m, s => if m == 4 then score b q s else level b q xs m s +
      level b q xs (m+1) (if m%2=0 then s-x else s+x)

private theorem level_eq (b q : Int) (xs : List Int) (m : Nat) (s : Int) :
    level b q xs m s = sumOver (phase b q m s) xs := by
  induction xs generalizing m s with
  | nil => simp [level, sumOver, phase]
  | cons x xs ih =>
    by_cases h : m = 4
    · subst m
      have he : phase b q 4 s = fun l => if l = [] then score b q s else 0 := by
        funext l; cases l <;> simp [phase]
      rw [he]; simpa [level,sumOver] using (empty_sublists_sum (score b q s) (x::xs)).symm
    · have he : sumOver (phase b q m s) (x::xs) =
          sumOver (phase b q m s) xs + sumOver (fun l => phase b q m s (x::l)) xs := by
        simpa [sumOver,List.map_append,List.sum_append,Function.comp_def] using
          ((List.sublists_cons_perm_append x xs).map (phase b q m s)).sum_eq
      rw [he]
      simp only [level,phase,beq_iff_eq,if_neg h,ih]

private theorem phase_zero (b q : Int) : phase b q 0 0 = contribution b q := by
  funext l
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, _ | ⟨_, _⟩⟩⟩⟩⟩ <;>
    simp [phase,contribution] <;> congr 1 <;> ring

/-- Evaluate Wang's cutoff-four word volume at distance two. -/
private def eval (xs : List Bool) : Nat :=
  let b : Int := (xs.count false : Int) - xs.count true
  let q : Int := (xs.count true : Int) - 2
  score b q 0 + level b q (heightsFrom 0 xs) 0 0

private theorem eval_eq (xs : List Bool) (h : 4 < xs.length) :
    WangEight.Original.volume xs.length 4 2 (asWord xs) = eval xs := by
  rw [four_word_volume xs 2 (by omega)]
  simp only [eval,level_eq,phase_zero, Nat.cast_ofNat]

private def tree (test : List Bool → Bool) (acc : List Bool) : Nat → Bool
  | 0 => test acc
  | n+1 => tree test (false::acc) n && tree test (true::acc) n

private theorem tree_sound (test : List Bool → Bool) (xs acc : List Bool)
    (h : tree test acc xs.length = true) : test (xs.reverse ++ acc) = true := by
  induction xs generalizing acc with
  | nil => simpa [tree] using h
  | cons e xs ih =>
    simp only [List.length_cons, tree, Bool.and_eq_true] at h
    cases e <;> simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    · exact ih (false::acc) h.1
    · exact ih (true::acc) h.2

private def sortedTest (xs : List Bool) : Bool :=
  decide (eval xs ≤ eval (sortedWord xs))

set_option maxRecDepth 100000
set_option Elab.async false
set_option maxHeartbeats 20000000

private theorem check_children (test : List Bool → Bool) (acc : List Bool) (n : Nat)
    (hf : tree test (false::acc) n = true) (ht : tree test (true::acc) n = true) :
    tree test acc (n+1) = true := by simp [tree,hf,ht]

-- Keep each kernel reduction to eight centers, so each certificate remains small.
private theorem small5 : tree sortedTest [] 5 = true := by
  iterate 2 (all_goals apply check_children)
  all_goals decide +kernel

private theorem small6 : tree sortedTest [] 6 = true := by
  iterate 3 (all_goals apply check_children)
  all_goals decide +kernel

private theorem small7 : tree sortedTest [] 7 = true := by
  iterate 4 (all_goals apply check_children)
  all_goals decide +kernel

private theorem small8 : tree sortedTest [] 8 = true := by
  iterate 5 (all_goals apply check_children)
  all_goals decide +kernel

private theorem small9 : tree sortedTest [] 9 = true := by
  iterate 6 (all_goals apply check_children)
  all_goals decide +kernel

/-- The finite base of the radius-two argument, for every word of length 5 through 9. -/
theorem radius_two_small (xs : List Bool) (hd : 4 < xs.length) (hn : xs.length ≤ 9) :
    WangEight.Original.volume xs.length 4 2 (asWord xs) ≤
    WangEight.Original.volume (sortedWord xs).length 4 2 (asWord (sortedWord xs)) := by
  have hx : tree sortedTest [] xs.reverse.length = true := by
    rw [List.length_reverse]
    generalize he : xs.length = n at hd hn ⊢
    have cases : n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl
    · exact small5
    · exact small6
    · exact small7
    · exact small8
    · exact small9
  have hh := tree_sound sortedTest xs.reverse [] hx
  simp only [List.reverse_reverse, List.append_nil, sortedTest, decide_eq_true_eq] at hh
  have hl : (sortedWord xs).length = xs.length := by
    rw [word_length_counts (sortedWord xs), count_sorted_false, count_sorted_true,
      ← word_length_counts]
  rw [eval_eq xs hd, eval_eq (sortedWord xs) (by omega)]
  exact hh

/-- Pull back a list comparison for a fixed length to Wang's original word coordinates. -/
private theorem comparison_of_lists {n k d : Nat} (y : Fin n → Fin 2)
    (h : ∀ xs : List Bool, xs.length = n →
      WangEight.Original.volume xs.length k d (asWord xs) ≤
      WangEight.Original.volume (sortedWord xs).length k d (asWord (sortedWord xs))) :
    WangEight.Original.volume n k d y ≤ WangEight.Original.volume n k d (sortedCenter y) := by
  let xs := (List.finRange n).map (fun i => decide (y i = 1))
  have hx : xs.length = n := by simp [xs]
  have hc : xs.count true = weight y := by
    have hh := (List.nodup_finRange n).card_eq_countP (P := fun i => y i = 1)
    simpa [xs,List.count_eq_countP,Function.comp_def,weight] using hh.symm
  have hl : (sortedWord xs).length = n := by
    rw [word_length_counts (sortedWord xs),count_sorted_false,count_sorted_true,← word_length_counts,hx]
  have vol {m j : Nat} (e : m=j) (a : Fin m → Fin 2) (b : Fin j → Fin 2)
      (he : ∀ i, a i = b (Fin.cast e i)) :
      WangEight.Original.volume m k d a = WangEight.Original.volume j k d b := by
    subst j
    rw [show a=b from funext he]
  have hxv := vol hx (asWord xs) y (by
    intro i
    have hh (v : Fin 2) : (if v = 1 then (1 : Fin 2) else 0) = v := by fin_cases v <;> decide
    simpa [xs,asWord,Fin.cast] using hh (y (Fin.cast hx i)))
  have hsv := vol hl (asWord (sortedWord xs)) (sortedCenter y) (by
    intro i
    by_cases hi : i.val < xs.count true
    · have h' : i.val < (List.replicate (xs.count true) true).length := by simpa using hi
      simp [asWord,sortedWord,sortedCenter,← hc,List.getElem_append_left h',Fin.cast,hi]
    · have h' : (List.replicate (xs.count true) true).length ≤ i.val := by simpa using Nat.le_of_not_lt hi
      simp [asWord,sortedWord,sortedCenter,← hc,List.getElem_append_right h',Fin.cast,hi])
  rw [← hxv,← hsv]
  exact h xs hx

/-- All original centers at cutoff four and radius two for the lengths five through nine. -/
theorem radius_two_small_word {n} (y : Fin n → Fin 2) (hd : 4 < n) (hn : n ≤ 9) :
    WangEight.Original.volume n 4 2 y ≤ WangEight.Original.volume n 4 2 (sortedCenter y) :=
  comparison_of_lists y fun xs hl => radius_two_small xs (by omega) (by omega)

end WangSorting.Four
