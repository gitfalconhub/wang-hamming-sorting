import WangSorting.RunCore

namespace WangSorting.RunReduction

open WangSorting.RunProfiles WangSorting.LongRun

/-- The uniform cutoff-four proof reduces to singleton doubling and two
alternating profiles at each radius. Every intermediate comparison has proper
radius. The conclusion is Wang's original finite-coordinate comparison. -/
theorem cutoff_four_from_singleton_growth
    (one : ∀ (left right : List Nat) (r : Nat),
      (left.length+1+right.length)%2=0 →
      (∀ a ∈ left, 0 < a) → (∀ a ∈ right, 0 < a) →
      2*r < (left++1::right).sum →
      gap (word true (left++1::right)) 4 r ≤ gap (word true (left++2::right)) 4 r)
    (alternating : ∀ (m d : Nat), (m = 2*d+2 ∨ m = 2*d+4) →
      0 ≤ gap (word true (List.replicate m 1)) 4 d)
    {n d : Nat} (hn : 2*d < n) (y : WangEight.Words.Word n) :
    WangEight.Original.volume n 4 d y ≤ WangEight.Original.volume n 4 d (sortedCenter y) := by
  refine cutoff_four_from_capped_core d (fun _ => 1) (by omega) ?_ ?_ hn y
  · intro left right L
    dsimp only
    intro he _ hl hr hL hp
    let b : Bool := if left.length % 2 = 0 then true else false
    let u := word true left
    let v := word (!b) right
    have length_eq (l : Nat) : (insertRun u v b l).length = (left++l::right).sum := by
      have e := congrArg List.length (word_split true left right l)
      change (word true (left++l::right)).length = (insertRun u v b l).length at e
      rw [word_length] at e
      exact e.symm
    have one' (r : Nat) (hp' : 2*r < (insertRun u v b 1).length) :
        gap (insertRun u v b 1) 4 r ≤ gap (insertRun u v b 2) 4 r := by
      rw [length_eq] at hp'
      have hh := one left right r he hl hr hp'
      rw [word_split, word_split] at hh
      exact hh
    have growth := extension_from_singleton u v b one' L d (by omega) (by rwa [length_eq])
    rw [word_split, word_split]
    exact growth
  · intro ls he hbound hsmall hp
    have eq : ls = List.replicate ls.length 1 :=
      List.eq_replicate_length.mpr (fun l hl => by have := hsmall l hl; omega)
    have sumLen : ls.sum = ls.length := by
      conv_lhs => rw [eq]
      simp
    have alt := alternating ls.length d (by omega)
    rw [← eq] at alt
    exact alt

end WangSorting.RunReduction
