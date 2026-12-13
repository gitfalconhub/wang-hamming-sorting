import WangSorting.Bands
import WangSorting.Core

namespace WangSorting

def drift (xs : List Bool) : Int := (xs.count false : Int) - xs.count true

def sortedWord (xs : List Bool) : List Bool :=
  List.replicate (xs.count true) true ++ List.replicate (xs.count false) false

/-- Fixed-threshold count. Rotation keeps the threshold and total drift unchanged. -/
def arcPairs (q : Int) (xs : List Bool) : Nat :=
  pairCount (drift xs) q (heightsFrom 0 xs)

private theorem rotate_drift_append (xs ys : List Bool) :
    drift (xs ++ ys) = drift xs + drift ys := by simp [drift]; omega

private theorem rotate_heights_append (s : Int) (xs ys : List Bool) :
    heightsFrom s (xs ++ ys) = heightsFrom s xs ++ heightsFrom (s + drift xs) ys := by
  induction xs generalizing s with
  | nil => simp [heightsFrom, drift]
  | cons a xs ih =>
    cases a with
    | false =>
      have hd : s + 1 + drift xs = s + drift (false :: xs) := by simp [drift]; omega
      simp [heightsFrom, ih, hd]
    | true =>
      have hd : s - 1 + drift xs = s + drift (true :: xs) := by simp [drift]; omega
      simp [heightsFrom, ih, hd]

private theorem rotate_heights_shift (s t : Int) (xs : List Bool) :
    heightsFrom (s + t) xs = (heightsFrom s xs).map (· + t) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    cases a <;> simp only [heightsFrom, Bool.false_eq_true, if_false, if_true, List.map_cons,
      List.cons.injEq, true_and]
    · convert ih (s+1) using 2; omega
    · convert ih (s-1) using 2; omega

private theorem pairCount_shift (b q t : Int) (xs : List Int) :
    pairCount b q (xs.map (· + t)) = pairCount b q xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp [pairCount, fromHits, ih, List.map_map, Function.comp_def]

private theorem score_complement (b q t : Int) : score b q (b-t) = score b q t := by
  have h : b-t ≤ -q ∨ b+q ≤ b-t ↔ t ≤ -q ∨ b+q ≤ t := by omega
  simp only [score,h]

private theorem pairCount_snoc (b q : Int) (xs : List Int) :
    pairCount b q (xs ++ [b]) = fromHits b q 0 xs + pairCount b q xs := by
  induction xs with
  | nil => simp [pairCount,fromHits]
  | cons x xs ih =>
    simp [pairCount,fromHits,ih,List.sum_append,score_complement]
    omega

theorem arcPairs_cycle (q : Int) (a : Bool) (xs : List Bool) :
    arcPairs q (a :: xs) = arcPairs q (xs ++ [a]) := by
  let t : Int := if a then -1 else 1
  let b := drift (a::xs)
  have hb : drift (xs++[a]) = b := by cases a <;> simp [b,drift]
  have hend : t + drift xs = b := by cases a <;> simp [b,t,drift] <;> omega
  have hh : heightsFrom 0 (a::xs) = 0 :: heightsFrom t xs := by cases a <;> rfl
  unfold arcPairs
  rw [hb,hh,show drift (a::xs) = b from rfl]
  have shift : pairCount b q (heightsFrom t (xs++[a])) =
      pairCount b q (heightsFrom 0 (xs++[a])) := by
    have he := rotate_heights_shift 0 t (xs++[a])
    rw [zero_add] at he
    rw [he, pairCount_shift]
  rw [← shift,rotate_heights_append,hend]
  simp [heightsFrom,pairCount_snoc,pairCount]

theorem arcPairs_rotate (q : Int) (xs ys : List Bool) :
    arcPairs q (xs ++ ys) = arcPairs q (ys ++ xs) := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    calc
      _ = arcPairs q ((xs ++ ys) ++ [a]) := arcPairs_cycle q a (xs ++ ys)
      _ = arcPairs q ((ys ++ [a]) ++ xs) := by rw [List.append_assoc, ih]
      _ = _ := by simp

private theorem walk_length (s : Int) (xs : List Bool) : (heightsFrom s xs).length = xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => simp [heightsFrom, ih]

private theorem hits_add_band (b q h : Int) (ys : List Int) :
    fromHits b q h ys + bandVisits (h-q) (b+h+q) ys = ys.length := by
  induction ys with
  | nil => rfl
  | cons a ys ih =>
    have aux : ¬ (a-h ≤ -q ∨ b+q ≤ a-h) ↔ h-q < a ∧ a < b+h+q := by omega
    by_cases hh : a-h ≤ -q ∨ b+q ≤ a-h
    · have hnot : ¬(h-q < a ∧ a < b+h+q) := by omega
      have hs : score b q (a-h) = 1 := if_pos hh
      simp only [fromHits, List.map_cons, List.sum_cons, List.length_cons, bandVisits,
        List.filter_cons, hnot, decide_false, Bool.false_eq_true, if_false, hs] at *
      omega
    · have hpos := aux.mp hh
      have hs : score b q (a-h) = 0 := if_neg hh
      have hd : decide (h-q < a ∧ a < b+h+q) = true := decide_eq_true hpos
      simp only [fromHits, List.map_cons, List.sum_cons, List.length_cons, bandVisits,
        List.filter_cons, hd, if_true, hs] at ih ⊢
      omega

theorem arcPairs_insert (q : Int) (xs : List Bool) :
    arcPairs q (false :: true :: xs) = arcPairs q xs + score (drift xs) q 1 +
      fromHits (drift xs) q 0 (heightsFrom 0 xs) +
      fromHits (drift xs) q 1 (heightsFrom 0 xs) := by
  have dd : drift (false :: true :: xs) = drift xs := by simp [drift]
  have hh : heightsFrom 0 (false::true::xs) = 0::1::heightsFrom 0 xs := rfl
  simp [arcPairs,dd,hh,pairCount,fromHits,Nat.add_left_comm,Nat.add_assoc,Nat.add_comm]

@[simp] theorem count_sorted_true (xs : List Bool) : (sortedWord xs).count true = xs.count true := by
  simp [sortedWord,List.count_replicate]

@[simp] theorem count_sorted_false (xs : List Bool) : (sortedWord xs).count false = xs.count false := by
  simp [sortedWord,List.count_replicate]

@[simp] theorem drift_sorted (xs : List Bool) : drift (sortedWord xs) = drift xs := by
  simp [drift]

private theorem sorted_length (xs : List Bool) : (sortedWord xs).length = xs.length := by
  simp only [sortedWord,List.length_append,List.length_replicate]
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a <;> simp <;> omega

private theorem sorted_or_transition (xs : List Bool) :
    xs = sortedWord xs ∨ ∃ as bs, xs = as ++ false :: true :: bs := by
  induction xs with
  | nil => left; rfl
  | cons x xs ih =>
    rcases ih with hs | ⟨as,bs,hab⟩
    · cases x with
      | true =>
        left
        calc
          _ = true :: sortedWord xs := congrArg (true :: ·) hs
          _ = _ := by simp [sortedWord,List.replicate_succ]
      | false =>
        cases he : xs.count true with
        | zero =>
          left
          calc
            _ = false :: sortedWord xs := congrArg (false :: ·) hs
            _ = _ := by simp [sortedWord,he,List.replicate_succ]
        | succ u =>
          right
          refine ⟨[],List.replicate u true ++ List.replicate (xs.count false) false,?_⟩
          calc
            _ = false :: sortedWord xs := congrArg (false :: ·) hs
            _ = _ := by simp [sortedWord,he,List.replicate_succ]
    · exact Or.inr ⟨x::as,bs,congrArg (x :: ·) hab⟩

private theorem sorted_insert (xs : List Bool) :
    sortedWord (false::true::xs) = (true :: sortedWord xs) ++ [false] := by
  simp only [sortedWord, List.count_cons_self, List.count_cons_of_ne (by decide : true ≠ false),
    List.count_cons_of_ne (by decide : false ≠ true)]
  rw [List.replicate_succ (a := true), List.replicate_succ' (a := false)]
  simp

/-- Inserting a zero and a one grows the sorted count at least as much, provided the
    two individual occupation comparisons hold for the smaller word. -/
theorem arcPairs_insertion_step (q : Int) (xs : List Bool)
    (hold : arcPairs q xs ≤ arcPairs q (sortedWord xs))
    (hband : ∀ h : Int, h = 0 ∨ h = 1 →
      bandVisits (h-q) (drift xs+h+q) (heightsFrom 0 (sortedWord xs)) ≤
        bandVisits (h-q) (drift xs+h+q) (heightsFrom 0 xs)) :
    arcPairs q (false::true::xs) ≤ arcPairs q (sortedWord (false::true::xs)) := by
  have hhit (h : Int) (hh : h=0 ∨ h=1) :
      fromHits (drift xs) q h (heightsFrom 0 xs) ≤
        fromHits (drift xs) q h (heightsFrom 0 (sortedWord xs)) := by
    have a := hits_add_band (drift xs) q h (heightsFrom 0 xs)
    have b := hits_add_band (drift xs) q h (heightsFrom 0 (sortedWord xs))
    have c := hband h hh
    rw [walk_length] at a
    rw [walk_length,sorted_length] at b
    omega
  rw [sorted_insert,← arcPairs_cycle,arcPairs_insert,arcPairs_insert,drift_sorted]
  have h0 := hhit 0 (Or.inl rfl)
  have h1 := hhit 1 (Or.inr rfl)
  omega

/-- Reduction of the all-length sorting theorem for boundary pairs to the two walk bands. -/
theorem arcPairs_sorted_of_bands (q : Int)
    (hband : ∀ (xs : List Bool), xs.count true ≤ xs.count false →
      ∀ h : Int, h = 0 ∨ h = 1 →
        bandVisits (h-q) (drift xs+h+q) (heightsFrom 0 (sortedWord xs)) ≤
        bandVisits (h-q) (drift xs+h+q) (heightsFrom 0 xs)) (xs : List Bool)
    (hw : xs.count true ≤ xs.count false) :
    arcPairs q xs ≤ arcPairs q (sortedWord xs) := by
  suffices general : ∀ n (ys : List Bool), ys.length = n → ys.count true ≤ ys.count false →
      arcPairs q ys ≤ arcPairs q (sortedWord ys) from general _ xs rfl hw
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ys hn hweight
    rcases sorted_or_transition ys with hs | ⟨as,bs,hab⟩
    · exact le_of_eq (congrArg (arcPairs q) hs)
    · subst ys
      let small := bs ++ as
      have hsz : small.length < n := by simp [small] at *; omega
      have hwt : small.count true ≤ small.count false := by simp [small] at *; omega
      have smaller := ih small.length hsz small rfl hwt
      have step := arcPairs_insertion_step q small smaller (hband small hwt)
      have hs : sortedWord (as ++ false :: true :: bs) = sortedWord (false :: true :: small) := by
        simp [sortedWord,small,Nat.add_comm,Nat.add_assoc]
      rw [hs,arcPairs_rotate q as]
      exact step

theorem arcPairs_sorted (q : Int) (xs : List Bool) (hw : xs.count true ≤ xs.count false) :
    arcPairs q xs ≤ arcPairs q (sortedWord xs) := by
  apply arcPairs_sorted_of_bands q _ xs hw
  intro ys hy h hh
  exact bandVisits_sorted_le ys q h hy hh

private theorem heights_complement (s : Int) (xs : List Bool) :
    heightsFrom (-s) (xs.map (!·)) = (heightsFrom s xs).map (-·) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    cases a <;> simp only [List.map_cons, heightsFrom, Bool.not_false, Bool.not_true,
      if_true, Bool.false_eq_true, if_false, List.cons.injEq, true_and]
    · convert ih (s+1) using 2; omega
    · convert ih (s-1) using 2; omega

private theorem score_reflect (b q s : Int) :
    score (-b) (b+q) (-s) = score b q s := by
  have h : -s ≤ -(b+q) ∨ -b+(b+q) ≤ -s ↔ s ≤ -q ∨ b+q ≤ s := by omega
  simp only [score,h]

private theorem pairCount_reflect (b q : Int) (xs : List Int) :
    pairCount (-b) (b+q) (xs.map (-·)) = pairCount b q xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have hneg (x : Int) : -x - -a = -(x-a) := by omega
    simp only [List.map_cons,pairCount,fromHits,List.map_map,Function.comp_def,ih,hneg,score_reflect]

private theorem complement_counts (xs : List Bool) :
    (xs.map (!·)).count false = xs.count true ∧ (xs.map (!·)).count true = xs.count false := by
  induction xs with
  | nil => simp
  | cons a xs ih => cases a <;> simp [ih]

theorem arcPairs_complement (q : Int) (xs : List Bool) :
    arcPairs (drift xs + q) (xs.map (!·)) = arcPairs q xs := by
  have hc := complement_counts xs
  have hb : drift (xs.map (!·)) = -drift xs := by simp [drift,hc]
  have hh := heights_complement 0 xs
  rw [neg_zero] at hh
  simp only [arcPairs,hb,hh,pairCount_reflect]

/-- For arbitrary weight, the sorted center maximizes the boundary-pair part of
    the cutoff-two volume. Radius admissibility is only needed by the word-count bridge. -/
theorem arcPairs_sorted_radius (xs : List Bool) (d : Nat) :
    arcPairs ((xs.count true : Int) - d) xs ≤
      arcPairs ((xs.count true : Int) - d) (sortedWord xs) := by
  by_cases hw : xs.count true ≤ xs.count false
  · exact arcPairs_sorted _ _ hw
  · let q := (xs.count true : Int) - d
    let b := drift xs
    have hc := complement_counts xs
    have hcs : (xs.map (!·)).count true ≤ (xs.map (!·)).count false := by omega
    have small := arcPairs_sorted (b+q) _ hcs
    have hr : arcPairs (b+q) (sortedWord (xs.map (!·))) =
        arcPairs (b+q) ((sortedWord xs).map (!·)) := by
      simpa [sortedWord,hc,List.map_replicate] using
        arcPairs_rotate (b+q) (List.replicate (xs.count false) true)
          (List.replicate (xs.count true) false)
    rw [hr] at small
    change arcPairs (drift xs + q) (xs.map (!·)) ≤
      arcPairs (drift xs + q) ((sortedWord xs).map (!·)) at small
    rw [arcPairs_complement,← drift_sorted xs,arcPairs_complement] at small
    exact small

end WangSorting
