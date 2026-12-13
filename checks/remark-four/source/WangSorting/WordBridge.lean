import WangSorting.Boundary
import WangSorting.Walk
import WangSorting.Four

namespace WangSorting

open Finset WangEight.Words WangEight.Cuts WangEight.Prefix Boundary

/-- The standard bit convention: a true list entry represents the bit 1. -/
def asWord (xs : List Bool) : Word xs.length :=
  fun i => if xs[i.val] then 1 else 0

def bitStep (e : Bool) : ℤ := if e then -1 else 1

private theorem opposite_spins (xs : List Bool) :
    spins (opposite (asWord xs)) = xs.map bitStep := by
  unfold spins
  rw [← List.ofFn_getElem_eq_map]
  congr 1
  funext i
  change spin (1 - (if xs[i.val] then (1 : Fin 2) else 0)) = bitStep xs[i.val]
  cases xs[i.val] <;> decide

private theorem steps_prefixes (xs : List Bool) (p : Int) :
    prefixes (xs.map bitStep) p = heightsFrom p xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons a xs ih => cases a <;> simp [prefixes, heightsFrom, bitStep, ih, sub_eq_add_neg]

private theorem steps_total (xs : List Bool) :
    (xs.map bitStep).sum = (xs.count false : ℤ) - xs.count true := by
  induction xs with
  | nil => simp
  | cons a xs ih => cases a <;> simp [ih,bitStep] <;> omega

theorem word_length_counts (xs : List Bool) : xs.length = xs.count false + xs.count true := by
  induction xs with
  | nil => simp
  | cons a xs ih => cases a <;> simp [ih] <;> omega

private theorem both_flipped {n} (x y : Word n) :
    hammingDist (opposite x) (opposite y) = hammingDist x y := mapBits_dist _ x y

theorem volume_complement {n k d} (y : Word n) :
    WangEight.Original.volume n k d y = WangEight.Original.volume n k d (opposite y) := by
  rw [← WangEight.Original.volume_eq, ← WangEight.Original.volume_eq]
  apply card_equiv (mapBits_involutive (n:=n) (fun _ => true)).toPerm
  intro x
  change x ∈ univ.filter _ ↔ opposite x ∈ univ.filter _
  simp [opposite_jumps,both_flipped]

private theorem volume_sum' {n k d : ℕ} (hk : k % 2 = 0) (hd : 2*d < n) (y : Word n) :
    WangEight.Original.volume n k d y =
      ((prefixes (spins y) 0).sublists.map (cutScore n k d (total y))).sum := by
  cases n with
  | zero => omega
  | succ n => exact volume_eq_sum hk hd y

/-- General even-cutoff formula in the same bit convention and list model as the induction. -/
theorem even_volume_list (xs : List Bool) (k d : ℕ) (hk : k % 2 = 0) (hd : 2*d < xs.length) :
    WangEight.Original.volume xs.length k d (asWord xs) =
      ((heightsFrom 0 xs).sublists.map (cutScore xs.length k d
        ((xs.count false : ℤ) - xs.count true))).sum := by
  rw [volume_complement, volume_sum' hk hd, opposite_spins, steps_prefixes]
  have ht : total (opposite (asWord xs)) = (xs.map bitStep).sum := by
    rw [← opposite_spins]
    simp [total, spins,List.sum_ofFn]
  rw [ht, steps_total]

private theorem abs_iff_score {n d : ℕ} {b q : ℤ} (hb : (n:ℤ) - 2*d = b+2*q) (v : ℤ) :
    ((n:ℤ)-2*d ≤ |b-2*v|) ↔ v ≤ -q ∨ b+q ≤ v := by
  simp only [le_abs']
  omega

/-- Contributions of the two constant words and the nonconstant intervals at cutoff two. -/
theorem two_word_volume (xs : List Bool) (d : ℕ) (hd : 2*d < xs.length) :
    let b : ℤ := (xs.count false : ℤ) - xs.count true
    let q : ℤ := (xs.count true : ℤ) - d
    WangEight.Original.volume xs.length 2 d (asWord xs) =
      score b q 0 + pairCount b q (heightsFrom 0 xs) := by
  dsimp only
  let b := (xs.count false : ℤ) - xs.count true
  let q := (xs.count true : ℤ) - d
  have hb : (xs.length : ℤ) - 2*d = b+2*q := by
    dsimp [b,q]; have := word_length_counts xs; omega
  have split (l : List ℤ) : cutScore xs.length 2 d b l =
      (if l = [] then score b q 0 else 0) + pairValue b q l := by
    rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, tail⟩⟩⟩
    · simp [cutScore,pairValue,reverseAlt,score]
      rcases le_total 0 b with h | h
      · rw [abs_of_nonneg h]; split_ifs <;> omega
      · rw [abs_of_nonpos h]; split_ifs <;> omega
    · simp [cutScore,pairValue]
    · simp [cutScore,pairValue,reverseAlt,score,abs_iff_score hb]
    · simp [cutScore,pairValue,show ¬(tail.length+1+1+1 ≤ 2) by omega]
  change _ = score b q 0 + pairCount b q _
  rw [even_volume_list xs 2 d (by decide) hd]
  change ((heightsFrom 0 xs).sublists.map (cutScore xs.length 2 d b)).sum = _
  simp only [funext split,List.sum_map_add,empty_sublists_sum,pairCount_eq_sublists]

/-- The same exact decomposition at cutoff four includes four-boundary configurations. -/
theorem four_word_volume (xs : List Bool) (d : ℕ) (hd : 2*d < xs.length) :
    let b : ℤ := (xs.count false : ℤ) - xs.count true
    let q : ℤ := (xs.count true : ℤ) - d
    WangEight.Original.volume xs.length 4 d (asWord xs) =
      score b q 0 + Four.sumOver (Four.contribution b q) (heightsFrom 0 xs) := by
  dsimp only
  let b := (xs.count false : ℤ) - xs.count true
  let q := (xs.count true : ℤ) - d
  have hb : (xs.length : ℤ) - 2*d = b+2*q := by
    dsimp [b,q]; have := word_length_counts xs; omega
  have split (l : List ℤ) : cutScore xs.length 4 d b l =
      (if l = [] then score b q 0 else 0) + Four.contribution b q l := by
    rcases l with _ | ⟨a, _ | ⟨b', _ | ⟨c, _ | ⟨e, _ | ⟨x, tail⟩⟩⟩⟩⟩
    · simp [cutScore,Four.contribution,reverseAlt,score]
      rcases le_total 0 b with h | h
      · rw [abs_of_nonneg h]; split_ifs <;> omega
      · rw [abs_of_nonpos h]; split_ifs <;> omega
    · simp [cutScore,Four.contribution]
    · simp [cutScore,Four.contribution,reverseAlt,score,abs_iff_score hb]
    · simp [cutScore,Four.contribution]
    · simp [cutScore,Four.contribution,reverseAlt,score,abs_iff_score hb]
      split_ifs <;> omega
    · simp [cutScore,Four.contribution,show ¬(tail.length+1+1+1+1+1 ≤ 4) by omega]
  change _ = score b q 0 + Four.sumOver (Four.contribution b q) _
  rw [even_volume_list xs 4 d (by decide) hd]
  change ((heightsFrom 0 xs).sublists.map (cutScore xs.length 4 d b)).sum = _
  simp only [funext split,List.sum_map_add,empty_sublists_sum,Four.sumOver]

end WangSorting
