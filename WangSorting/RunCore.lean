import WangSorting.RunMarks
import WangSorting.DynamicSlope
import WangSorting.RunReduction

namespace WangSorting.RunReduction

open WangSorting.RunProfiles WangSorting.LongRun WangSorting.Flips

private theorem constant_gap (c : Bool) (len k d : Nat) :
    gap (List.replicate len c) k d = 0 := by
  cases c <;> simp [gap, sortedWord, List.count_replicate]

/-- For each fixed proper radius, verify only the positive capped profiles with
a positive even number of runs at most four plus twice the radius. The local
growth bound may depend on the radius and on the number of runs. The conclusion
uses Wang's original linear changes and finite-coordinate words. -/
theorem cutoff_four_from_capped_core (d : Nat) (cap : Nat → Nat)
    (hcap : ∀ m, 0 < cap m)
    (growth : ∀ left right L,
      let m := left.length+1+right.length
      m % 2 = 0 → m ≤ 4+2*d →
      (∀ a ∈ left, 0 < a) → (∀ a ∈ right, 0 < a) →
      cap m ≤ L → 2*d < (left ++ L :: right).sum →
      gap (word true (left ++ L :: right)) 4 d ≤
        gap (word true (left ++ (L+1) :: right)) 4 d)
    (base : ∀ ls : List Nat, ls.length % 2 = 0 → ls.length ≤ 4+2*d →
      (∀ a ∈ ls, 0 < a ∧ a ≤ cap ls.length) → 2*d < ls.sum →
      0 ≤ gap (word true ls) 4 d)
    {n : Nat} (hn : 2*d < n) (y : WangEight.Words.Word n) :
    WangEight.Original.volume n 4 d y ≤ WangEight.Original.volume n 4 d (sortedCenter y) := by
  apply sorted_volume_of_list y
  intro xs hx
  suffices h : 0 ≤ gap xs 4 d by
    simp only [gap, sub_nonneg, value] at h
    exact_mod_cast h
  by_cases hOne : true ∈ xs
  · by_cases hZero : false ∈ xs
    · obtain ⟨ls, hm, hpos, hsum, hgap⟩ := nonconstant_profile xs hOne hZero d
      have proper : 2*d < ls.sum := by omega
      by_cases hfew : ls.length ≤ 4+2*d
      · rw [← hgap]
        apply reduce_to_capped_profiles true d (cap ls.length) ls.length (hcap _) _ _ ls
          rfl hpos proper
        · intro left right l hlen hl hr hc hp
          apply growth left right l
          · simpa only [hlen] using hm
          · simpa only [hlen] using hfew
          · exact hl
          · exact hr
          · simpa only [hlen] using hc
          · exact hp
        · intro p hlen hsmall hp
          exact base p (hlen.symm ▸ hm) (hlen.symm ▸ hfew) (by simpa only [hlen] using hsmall) hp
      · rw [← hgap]
        have hlen : 0 < (word true ls).length := by simp; omega
        let _ : NeZero (word true ls).length := ⟨by omega⟩
        have hmarks := marks_even_profile true ls hlen hm hpos
        have hzero := volume_zero_of_many_marks (asWord (word true ls)) (k:=4) (d:=d)
          (by decide) (by omega)
        unfold gap value
        rw [hzero, Nat.cast_zero, sub_zero]
        positivity
    · have eq : xs = List.replicate xs.length true := List.eq_replicate_length.mpr
        (fun b hb => by cases b <;> simp_all)
      rw [eq, constant_gap]
  · have eq : xs = List.replicate xs.length false := List.eq_replicate_length.mpr
      (fun b hb => by cases b <;> simp_all)
    rw [eq, constant_gap]

/-- Kernel-checked reduction of a fixed-radius comparison to a bounded
finite collection of run profiles with individual lengths at most (d+1). -/
theorem cutoff_four_from_long_run_core (d : Nat)
    (base : ∀ ls : List Nat, ls.length % 2 = 0 → ls.length ≤ 4+2*d →
      (∀ a ∈ ls, 0 < a ∧ a ≤ d+1) → 2*d < ls.sum → 0 ≤ gap (word true ls) 4 d)
    {n : Nat} (hn : 2*d < n) (y : WangEight.Words.Word n) :
    WangEight.Original.volume n 4 d y ≤ WangEight.Original.volume n 4 d (sortedCenter y) := by
  refine cutoff_four_from_capped_core d (fun _ => d+1) (by omega) ?_ base hn y
  intro left right L
  dsimp only
  intro _ _ _ _ hL hp
  rw [word_split, word_split]
  exact monotone_cutoff_four _ _ _ _ d hL (by rwa [← word_split, word_length])


/-- To extend one run of an even circular profile, cut at that run, remove it,
and use the resulting odd profile. The rooted word has precisely twice as many
linear changes as its number of runs of the removed color. -/
theorem extend_profile_at_seam (left right : List Nat) (L d : Nat)
    (even : (left.length+1+right.length)%2 = 0)
    (hl : ∀ a ∈ left, 0 < a) (hr : ∀ a ∈ right, 0 < a)
    (proper : 2*d < (left++L::right).sum)
    (grow : ∀ (B : List Bool) (b : Bool) (j : Nat),
      (left.length+1+right.length)/2 = j+1 →
      0 < B.length → j ≤ B.count b → j+1 ≤ B.count (!b) →
      WangEight.Original.jumps (asWord B) = 2*j →
      2*d < B.length+L →
      gap (B++List.replicate L b) 4 d ≤ gap (B++List.replicate (L+1) b) 4 d) :
    gap (word true (left++L::right)) 4 d ≤
      gap (word true (left++(L+1)::right)) 4 d := by
  let b : Bool := if left.length % 2 = 0 then true else false
  let u := word true left
  let v := word (!b) right
  let B := word (!b) (right++left)
  let j := (right.length+left.length)/2
  have endBit : (if right.length % 2 = 0 then !b else !(!b)) = true := by
    by_cases h : left.length % 2 = 0
    · have r : right.length % 2 ≠ 0 := by omega
      simp [b, h, r]
    · have r : right.length % 2 = 0 := by omega
      simp [b, h, r]
  have eqB : B = v++u := by
    dsimp only [B,u,v]
    rw [word_append, endBit]
  have parity : (right++left).length = 2*j+1 := by
    dsimp [j]
    simp only [List.length_append]
    omega
  have pos : ∀ a ∈ right++left, 0 < a := by
    intro a h
    exact (List.mem_append.mp h).elim (hr a) (hl a)
  have len : 0 < B.length := by
    cases h : right++left with
    | nil => simp [h] at parity
    | cons a rest =>
      have ha := pos a (by simp [h])
      simp only [B, word_length, h, List.sum_cons]
      omega
  have cnt : j ≤ B.count b := by
    simpa [B, Bool.not_not] using other_count_odd (!b) (right++left) j parity pos
  have opp : j+1 ≤ B.count (!b) := first_count_odd (!b) (right++left) j parity pos
  have jumps := jumps_odd_profile (!b) (right++left) j parity pos
  have total : B.length+L = (left++L::right).sum := by
    simp only [B, word_length, List.sum_append, List.sum_cons]
    omega
  have half : (left.length+1+right.length)/2 = j+1 := by
    simp only [List.length_append] at parity
    omega
  have step := grow B b j half len cnt opp jumps (by omega)
  have bridge (l : Nat) :
      gap (word true (left++l::right)) 4 d = gap (B++List.replicate l b) 4 d := by
    rw [word_split]
    change gap (insertRun u v b l) 4 d = _
    have rotation := gap_append_comm (u++List.replicate l b) v 4 d (by decide)
    simpa [insertRun, eqB, List.append_assoc] using rotation
  simpa only [bridge] using step

/-- In an even circular profile, a run of length at least
`max 1 (d+2 - (number of runs)/2)` can be extended without decreasing the gap. -/
theorem extend_strict_profile (left right : List Nat) (L d : Nat)
    (even : (left.length+1+right.length)%2 = 0)
    (hl : ∀ a ∈ left, 0 < a) (hr : ∀ a ∈ right, 0 < a)
    (cap : max 1 (d+2-(left.length+1+right.length)/2) ≤ L)
    (proper : 2*d < (left++L::right).sum) :
    gap (word true (left++L::right)) 4 d ≤
      gap (word true (left++(L+1)::right)) 4 d := by
  apply extend_profile_at_seam left right L d even hl hr proper
  intro B b j half len cnt _ jumps hp
  have cap' : d+2-(left.length+1+right.length)/2 ≤ L :=
    le_trans (le_max_right _ _) cap
  rw [half] at cap'
  have positive : 0 < L := lt_of_lt_of_le Nat.zero_lt_one
    (le_trans (le_max_left _ _) cap)
  apply DynamicSlope.strict_dynamic B b L d len positive hp <;> omega

/-- A sufficient finite core with the run-count-dependent cap, at every radius. -/
theorem cutoff_four_from_strict_core (d : Nat)
    (base : ∀ ls : List Nat, ls.length%2=0 → ls.length ≤ 4+2*d →
      (∀ a ∈ ls, 0 < a ∧ a ≤ max 1 (d+2-ls.length/2)) →
      2*d < ls.sum → 0 ≤ gap (word true ls) 4 d)
    {n : Nat} (hn : 2*d < n) (y : WangEight.Words.Word n) :
    WangEight.Original.volume n 4 d y ≤ WangEight.Original.volume n 4 d (sortedCenter y) := by
  refine cutoff_four_from_capped_core d (fun m => max 1 (d+2-m/2))
    (fun m => lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) ?_ base hn y
  intro left right L
  dsimp only
  intro he _ hl hr hcap hp
  exact extend_strict_profile left right L d he hl hr hcap hp

end WangSorting.RunReduction
