import WangSorting.CoreCertificate
import WangSorting.RunReduction
import Mathlib.Data.List.Rotate

namespace WangSorting.CoreCertificate
open WangSorting.LongRun WangSorting.RunProfiles WangSorting.RunReduction

private theorem advance_flip (t q : Nat) (xs : List Bool) (a b : Nat) :
    advance t q (xs.map (!·)) b a = (advance t q xs a b).swap := by
  induction xs generalizing a b with
  | nil => rfl
  | cons c xs ih =>
    cases c <;> simp [advance, ih, Nat.add_comm]

private theorem value_flip (xs : List Bool) (d : Nat) :
    value (xs.map (!·)) 4 d = value xs 4 d := by
  by_cases h : xs=[]
  · simp [h]
  have pos : 0<xs.length := List.length_pos_iff.mpr h
  unfold value
  rw [← volume_eq xs pos _ _ (by decide), ← volume_eq _ (by simpa using pos) _ _ (by decide)]
  have tr (t q : Nat) : packedTrace (xs.map (!·)) t q = packedTrace xs t q := by
    simp only [packedTrace, advance_flip t q xs 0 1, advance_flip t q xs 1 0,Prod.fst_swap,Prod.snd_swap]
    omega
  simp only [volume,List.length_map,tr]

private theorem value_comm (u v : List Bool) (d : Nat) :
    value (u++v) 4 d = value (v++u) 4 d := by
  have h := gap_append_comm u v 4 d (by decide)
  have s : sortedWord (u++v)= sortedWord (v++u) := by simp [sortedWord,Nat.add_comm]
  unfold gap at h
  rw [s] at h
  omega

theorem gap_flip (xs : List Bool) (d : Nat) :
    gap (xs.map (!·)) 4 d = gap xs 4 d := by
  have counts : (xs.map (!·)).count false = xs.count true ∧
      (xs.map (!·)).count true = xs.count false := by
    induction xs with
    | nil => simp
    | cons a xs ih => cases a <;> simp [ih]
  have revs : sortedWord (xs.map (!·)) =
      ((List.replicate (xs.count false) false ++ List.replicate (xs.count true) true).map (!·)) := by
    simp [sortedWord,counts,List.map_replicate]
  simp only [gap,revs,value_flip]
  exact congrArg (fun z => z - value xs 4 d)
    (value_comm (List.replicate (xs.count false) false) (List.replicate (xs.count true) true) d)

theorem word_flip (b : Bool) (ls : List Nat) : word (!b) ls = (word b ls).map (!·) := by
  induction ls generalizing b with
  | nil => rfl
  | cons l ls ih =>
    simpa only [word, List.map_append, List.map_replicate] using
      congrArg (List.replicate l (!b) ++ ·) (ih (!b))

theorem word_rotate_gap (ls : List Nat) (d n : Nat) (he : ls.length%2=0) :
    gap (word true (ls.rotate n)) 4 d = gap (word true ls) 4 d := by
  induction n generalizing ls with
  | zero => simp
  | succ n ih =>
    cases ls with
    | nil => simp
    | cons a ls =>
      have odd : ls.length%2 ≠ 0 := by simp only [List.length_cons] at he; omega
      rw [List.rotate_cons_succ, ih (ls++[a]) (by simpa using he), word_split true ls [] a]
      simp only [if_neg odd, Bool.not_true, word,insertRun,List.append_nil]
      rw [gap_append_comm _ _ 4 d (by decide)]
      have flip := gap_flip (List.replicate a true ++ word false ls) d
      simpa only [List.map_append,List.map_replicate,Bool.not_true,← word_flip,Bool.not_false] using flip

/-- A base-(cap+1) ordering for choosing the first representative of a cyclic orbit. -/
def profileCode (cap : Nat) : List Nat → Nat
  | [] => 0
  | a::ls => a + (cap+1)*profileCode cap ls

/-- Only rotations with minimal code require an expensive word count. -/
def orbitGood (d cap : Nat) (ls : List Nat) : Bool :=
  if (List.range ls.length).any (fun j => profileCode cap (ls.rotate j) < profileCode cap ls)
  then true else good d ls

/-- Whole-orbit soundness follows by descent to a strictly smaller code. -/
theorem orbit_table_sound (d cap m : Nat) (ls : List Nat) (hlen : ls.length=m)
    (he : m%2=0) (hcap : ∀ l ∈ ls, 1≤l ∧ l≤cap) (hd : 2*d < ls.sum)
    (table : check (orbitGood d cap) cap [] m = true) : 0 ≤ gap (word true ls) 4 d := by
  generalize hcode : profileCode cap ls = size
  induction size using Nat.strong_induction_on generalizing ls with
  | h size ih =>
    have htested := check_sound (orbitGood d cap) cap ls [] hcap (hlen ▸ table)
    simp only [List.nil_append, orbitGood] at htested
    split at htested
    · rename_i smaller
      obtain ⟨j, _, hj⟩ := List.any_eq_true.mp smaller
      have smallerCode : profileCode cap (ls.rotate j) < size := by simpa [hcode] using hj
      have hlen' : (ls.rotate j).length = m := by simpa using hlen
      have hp : 2*d < (ls.rotate j).sum := by rwa [(ls.rotate_perm j).sum_eq]
      have h' := ih _ smallerCode (ls.rotate j) hlen' (fun l hl => hcap l (by simpa using hl)) hp rfl
      rwa [word_rotate_gap _ _ _ (hlen ▸ he)] at h'
    · exact good_sound _ _ hd htested

end WangSorting.CoreCertificate
