import WangSorting.WordBridge

namespace WangSorting.Four

/-- Change in volume from the new pairs and quartets when an up-down pair is inserted. -/
def increment (b q : Int) (hs : List Int) : Nat :=
  score b q 1 +
  (hs.map (fun i => score b q i)).sum +
  (hs.map (fun i => score b q (i-1))).sum +
  sumOver (two (fun i j => score b q (1+j-i))) hs +
  sumOver (three (fun i j k => score b q (i+k-j))) hs +
  sumOver (three (fun i j k => score b q (i-1+k-j))) hs

/-- Inserting 01 before an indexed binary word and raising its radius by one,
    at cutoff four in the original Hamming-ball problem. -/
theorem word_insertion (xs : List Bool) (d : Nat) (hd : 2*d < xs.length) :
    let b : Int := (xs.count false : Int) - xs.count true
    let q : Int := (xs.count true : Int) - d
    WangEight.Original.volume (false::true::xs).length 4 (d+1) (asWord (false::true::xs)) =
      WangEight.Original.volume xs.length 4 d (asWord xs) + increment b q (heightsFrom 0 xs) := by
  dsimp only
  have hnew : 2*(d+1) < (false::true::xs).length := by simp; omega
  rw [four_word_volume (false::true::xs) (d+1) hnew, four_word_volume xs d hd]
  simp only [List.count_cons_self, List.count_cons_of_ne (by decide : true ≠ false),
    List.count_cons_of_ne (by decide : false ≠ true), Nat.cast_add, Nat.cast_one,
    add_sub_add_right_eq_sub, heightsFrom, Bool.false_eq_true, if_false, if_true,
    Int.zero_add, sub_self]
  rw [insertion]
  unfold increment
  omega
end WangSorting.Four
