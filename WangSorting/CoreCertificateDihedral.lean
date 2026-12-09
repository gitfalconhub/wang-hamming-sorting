import WangSorting.CoreCertificateCompact
import Mathlib.Data.Fin.Rev

namespace WangSorting.CoreCertificate
open Finset WangEight.Words WangSorting.LongRun WangSorting.RunProfiles WangSorting.RunReduction

private def reverseWord {n : Nat} (xs : Word n) : Word n := fun i => xs i.rev

private theorem reverse_jumps {n : Nat} (x : Word n) : jumps (reverseWord x) = jumps x := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold jumps
    apply card_equiv (Fin.revPerm (n:=n))
    intro i
    change (i ∈ univ.filter (fun j : Fin n => x j.castSucc.rev ≠ x j.succ.rev)) ↔
      (i.rev ∈ univ.filter (fun j : Fin n => x j.castSucc ≠ x j.succ))
    simp only [mem_filter,mem_univ,true_and,Fin.rev_castSucc,Fin.rev_succ,ne_comm]

private theorem reverse_dist {n : Nat} (x y : Word n) :
    hammingDist (reverseWord x) (reverseWord y) = hammingDist x y := by
  unfold hammingDist
  apply card_equiv Fin.revPerm
  intro i
  change (i ∈ univ.filter (fun j : Fin n => x j.rev ≠ y j.rev)) ↔
    (i.rev ∈ univ.filter (fun j : Fin n => x j ≠ y j))
  simp

private theorem reverse_volume {n : Nat} (x : Word n) (k d : Nat) :
    WangEight.Original.volume n k d (reverseWord x) = WangEight.Original.volume n k d x := by
  rw [← WangEight.Original.volume_eq, ← WangEight.Original.volume_eq]
  symm
  have involution : Function.Involutive (reverseWord (n:=n)) := by
    intro y; funext i; simp [reverseWord]
  apply card_equiv involution.toPerm
  intro y
  change (y ∈ univ.filter fun z => jumps z ≤ k ∧ hammingDist z x ≤ d) ↔
    (reverseWord y ∈ univ.filter fun z => jumps z ≤ k ∧ hammingDist z (reverseWord x) ≤ d)
  simp [reverse_jumps,reverse_dist]

private theorem value_reverse (xs : List Bool) (k d : Nat) : value xs.reverse k d = value xs k d := by
  have congrVol {n m : Nat} (h : n=m) (y : Word n) (z : Word m)
      (e : ∀ i, y i = z (Fin.cast h i)) :
      WangEight.Original.volume n k d y = WangEight.Original.volume m k d z := by
    subst m; simpa using congrArg (WangEight.Original.volume n k d) (funext e)
  unfold value
  rw [← reverse_volume (asWord xs) k d]
  congr 1
  apply congrVol (List.length_reverse)
  intro i
  have he : xs.length-1-i.val = xs.length-(i.val+1) := by omega
  simp [asWord,reverseWord,List.getElem_reverse,Fin.rev,he]

private theorem gap_reverse (xs : List Bool) (d : Nat) : gap xs.reverse 4 d = gap xs 4 d := by
  have hs : sortedWord xs.reverse = sortedWord xs := by simp [sortedWord]
  simp only [gap,hs,value_reverse]

private theorem profile_rev (b : Bool) (ls : List Nat) :
    word (if ls.length%2=0 then !b else b) ls.reverse = (word b ls).reverse := by
  induction ls generalizing b with
  | nil => simp [word]
  | cons a ls ih =>
    simp only [List.reverse_cons,List.length_cons,word_append,List.length_reverse]
    by_cases he : ls.length%2=0
    · have hodd : (ls.length+1)%2 ≠ 0 := by omega
      simpa [word,he,hodd] using congrArg (· ++ List.replicate a b) (ih (!b))
    · have htwo : (ls.length+1)%2=0 := by omega
      simpa [word,he,htwo] using congrArg (· ++ List.replicate a b) (ih (!b))

theorem profile_reverse_gap (ls : List Nat) (d : Nat) (he : ls.length%2=0) :
    gap (word true ls.reverse) 4 d = gap (word true ls) 4 d := by
  have hr := profile_rev false ls
  simp [he] at hr
  rw [hr,gap_reverse]
  exact (gap_flip (word true ls) d) ▸ congrArg (fun xs => gap xs 4 d) (word_flip true ls)

/-- A closed arithmetic code represents each profile and its reflection. Only the
least code of their rotations incurs a word count. -/
def representativeGood (d cap : Nat) (ls : List Nat) : Bool :=
  let code := profileCode cap ls
  let rev := profileCode cap ls.reverse
  let top := (cap+1)^(ls.length-1)
  if rev < code || cheaperRotation (cap+1) top code ls.length code ||
      cheaperRotation (cap+1) top code ls.length rev then true else good d ls

theorem representative_sound (d cap m : Nat) (ls : List Nat) (hlen : ls.length=m)
    (he : m%2=0) (hcap : ∀ l ∈ ls, 1≤l ∧ l≤cap) (hd : 2*d < ls.sum)
    (table : check (representativeGood d cap) cap [] m = true) : 0 ≤ gap (word true ls) 4 d := by
  generalize hcode : profileCode cap ls = size
  induction size using Nat.strong_induction_on generalizing ls with
  | h size ih =>
    have htested := check_sound (representativeGood d cap) cap ls [] hcap (hlen ▸ table)
    simp only [List.nil_append, representativeGood] at htested
    split at htested
    · rename_i smaller
      simp only [Bool.or_eq_true,decide_eq_true_eq] at smaller
      have step (other : List Nat) (hs : profileCode cap other < profileCode cap ls)
          (perm : other.Perm ls) (inv : gap (word true other) 4 d = gap (word true ls) 4 d) :
          0 ≤ gap (word true ls) 4 d := by
        rw [← inv]
        exact ih _ (hs.trans_eq hcode) other (perm.length_eq.trans hlen)
          (fun l hl => hcap l (perm.mem_iff.mp hl)) (by rwa [perm.sum_eq]) rfl
      rcases smaller with (rev | rot) | revrot
      · exact step ls.reverse rev ls.reverse_perm (profile_reverse_gap _ _ (hlen ▸ he))
      · obtain ⟨j,hj⟩ := cheaper_sound cap _ _ ls (fun a ha => (hcap a ha).2) rot
        exact step (ls.rotate j) hj (ls.rotate_perm j) (word_rotate_gap _ _ _ (hlen ▸ he))
      · have hc : ∀ a ∈ ls.reverse, a ≤ cap := fun a h => (hcap a (by simpa using h)).2
        obtain ⟨j,hj⟩ := cheaper_sound cap _ ls.length ls.reverse hc (by simpa using revrot)
        exact step (ls.reverse.rotate j) hj ((ls.reverse.rotate_perm j).trans ls.reverse_perm)
          ((word_rotate_gap _ _ _ (by simpa [hlen] using he)).trans
            (profile_reverse_gap _ _ (hlen ▸ he)))
    · exact good_sound _ _ hd htested

end WangSorting.CoreCertificate
