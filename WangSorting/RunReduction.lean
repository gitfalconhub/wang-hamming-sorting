import WangSorting.LongRun
import WangSorting.Variation
import WangSorting.RunProfiles

namespace WangSorting.RunReduction

open WangSorting.LongRun WangSorting.RunProfiles

private theorem length_insert (u v : List Bool) (b : Bool) (L : Nat) :
    (insertRun u v b L).length = u.length + L + v.length := by
  simp [insertRun, Nat.add_assoc]

/-- At the largest proper radius in odd length, the sorting gap is zero at every cutoff. -/
theorem midpoint_gap (xs : List Bool) (k d : Nat) (hlen : xs.length = 2*d+1) :
    gap xs k d = 0 := by
  have eqLength : (sortedWord xs).length = xs.length := by
    rw [word_length_counts (sortedWord xs), count_sorted_false, count_sorted_true,
      ← word_length_counts]
  have both {n m : Nat} (h : n = m) (hm : m = 2*d+1)
      (y : WangEight.Words.Word n) (z : WangEight.Words.Word m) :
      WangEight.Original.volume n k d y = WangEight.Original.volume m k d z := by
    subst n
    exact Flips.odd_midpoint_equal hm k y z
  unfold gap value
  rw [both eqLength hlen (asWord (sortedWord xs)) (asWord xs), sub_self]

open WangSorting.TraceBridge in
/-- At an even cutoff, rotating a list across any chosen seam preserves the gap. -/
theorem gap_append_comm (u v : List Bool) (k d : Nat) (hk : k % 2 = 0) :
    gap (u ++ v) k d = gap (v ++ u) k d := by
  have source (xs : List Bool) (h : 0 < xs.length) :
      box k d (polynomial (asWord xs)) = value xs k d := by
    suffices h' : ∀ {n} (hn : 0<n) (y : WangEight.Words.Word n),
        box k d (polynomial y) = (WangEight.Original.volume n k d y : ℤ) by
      exact h' h (asWord xs)
    intro n hn y
    cases n with
    | zero => omega
    | succ n => exact even_volume_from_trace y k d hk
  by_cases h : 0 < (u ++ v).length
  · have h' : 0 < (v ++ u).length := by simp_all [Nat.add_comm]
    have sort : sortedWord (u ++ v) = sortedWord (v ++ u) := by
      simp [sortedWord, Nat.add_comm]
    rw [gap, gap, sort, ← source _ h, ← source _ h']
    unfold polynomial
    simp only [product_asWord, List.map_append, List.prod_append]
    rw [Matrix.trace_mul_comm]
  · simp [List.length_append] at h
    obtain ⟨rfl,rfl⟩ := h
    rfl

/-- The cutoff-two contribution produced by shortening a run is nonnegative. -/
theorem cutoff_two_gap_nonnegative (xs : List Bool) (d : Nat) (hp : 2*d < xs.length) :
    0 ≤ gap xs 2 d := by
  rw [gap, sub_nonneg]
  unfold value
  exact_mod_cast sorted_volume_two_list xs d hp

/-- A proof for the length-one to length-two extension at every proper radius
implies monotonicity for every extension of the same positive run. -/
theorem extension_from_singleton (u v : List Bool) (b : Bool)
    (one : ∀ r, 2*r < (insertRun u v b 1).length →
      gap (insertRun u v b 1) 4 r ≤ gap (insertRun u v b 2) 4 r)
    (L d : Nat) (hL : 0 < L) (hp : 2*d < (insertRun u v b L).length) :
    gap (insertRun u v b L) 4 d ≤ gap (insertRun u v b (L+1)) 4 d := by
  induction L generalizing d with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero => exact one d hp
    | succ j =>
      cases d with
      | zero =>
        exact monotone_cutoff_four u v b (j+2) 0 (by omega) hp
      | succ r =>
        simp only [length_insert] at hp
        have shorter : 2*r < (insertRun u v b (j+1)).length := by
          rw [length_insert]
          omega
        have two : 0 ≤ gap (insertRun u v b (j+1)) 2 r := by
          apply cutoff_two_gap_nonnegative
          rw [length_insert]
          omega
        have prev := ih r (by omega) shorter
        have step := gap_step_all u v b (j+1) 2 r (by decide)
        dsimp only at step
        norm_num1 at step
        change gap (insertRun u v b (j+2)) 4 (r+1) ≤
          gap (insertRun u v b (j+3)) 4 (r+1)
        change gap (insertRun u v b (j+3)) 4 (r+1) -
          gap (insertRun u v b (j+2)) 4 (r+1) =
          gap (insertRun u v b (j+2)) 4 r - gap (insertRun u v b (j+1)) 4 r +
            gap (insertRun u v b (j+1)) 2 r at step
        change gap (insertRun u v b (j+1)) 4 r ≤
          gap (insertRun u v b (j+2)) 4 r at prev
        omega

/-- Splitting a run profile around a designated block matches the original
word operation of inserting that run between fixed lists. -/
theorem word_split (b : Bool) (left right : List Nat) (L : Nat) :
    word b (left ++ L :: right) =
      insertRun (word b left) (word (!(if left.length % 2 = 0 then b else !b)) right)
        (if left.length % 2 = 0 then b else !b) L := by
  induction left generalizing b with
  | nil => simp [word, insertRun]
  | cons x left ih =>
    have toggle : (if (left.length+1) % 2 = 0 then b else !b) =
        (if left.length % 2 = 0 then !b else !(!b)) := by
      have alt : (left.length+1) % 2 = 0 ↔ left.length % 2 ≠ 0 := by omega
      by_cases h : left.length % 2 = 0 <;> simp [h, alt]
    simp only [List.cons_append, word, ih, List.length_cons, toggle, insertRun,
      Bool.not_not, List.append_assoc]

/-- Appending run profiles changes the next bit according to the prefix parity. -/
theorem word_append (b : Bool) (left right : List Nat) :
    word b (left++right) = word b left ++ word (if left.length % 2 = 0 then b else !b) right := by
  cases right with
  | nil => simp [word]
  | cons l right =>
    rw [word_split]
    simp only [insertRun, word, List.append_assoc]

/-- In a positive odd profile the other color occurs at least once in each
of the pairs preceding its last run. -/
theorem other_count_odd (b : Bool) (ls : List Nat) (m : Nat)
    (hlen : ls.length = 2*m+1) (hpos : ∀ l ∈ ls, 0 < l) :
    m ≤ (word b ls).count (!b) := by
  induction m generalizing ls with
  | zero => omega
  | succ m ih =>
    rcases ls with _ | ⟨u, _ | ⟨v, rest⟩⟩
    · simp at hlen
    · simp at hlen
    have hv := hpos v (by simp)
    have rem := ih rest (by simp at hlen; omega) (fun j hj => hpos j (by simp [hj]))
    rw [show word b (u::v::rest) = List.replicate u b ++ List.replicate v (!b) ++ word b rest by
      simp only [word, Bool.not_not, List.append_assoc]]
    cases b <;> simp [List.count_append, List.count_replicate] at rem ⊢ <;> omega

/-- The initial color occurs at least once per pair of runs and once in
the final run of a positive odd profile. -/
theorem first_count_odd (b : Bool) (ls : List Nat) (m : Nat)
    (hlen : ls.length = 2*m+1) (hpos : ∀ l ∈ ls, 0 < l) :
    m+1 ≤ (word b ls).count b := by
  induction m generalizing ls with
  | zero =>
    rcases ls with _ | ⟨l, _ | ⟨j, rest⟩⟩
    · simp at hlen
    · have hl := hpos l (by simp)
      simpa [word, List.count_replicate] using Nat.succ_le_of_lt hl
    · simp at hlen
  | succ m ih =>
    rcases ls with _ | ⟨u, _ | ⟨v, rest⟩⟩
    · simp at hlen
    · simp at hlen
    have hu := hpos u (by simp)
    have rem := ih rest (by simp at hlen; omega) (fun j hj => hpos j (by simp [hj]))
    rw [show word b (u::v::rest) = List.replicate u b ++ List.replicate v (!b) ++ word b rest by
      simp only [word, Bool.not_not, List.append_assoc]]
    cases b <;> simp [List.count_append, List.count_replicate] at rem ⊢ <;> omega

/-- At fixed radius, any verified local extension threshold reduces all positive
profiles to capped profiles of the same number of blocks. At odd middle length
the complement-pair identity supplies the case directly. -/
theorem reduce_to_capped_profiles (start : Bool) (d cap m : Nat) (hcap : 0 < cap)
    (growth : ∀ left right L, left.length + 1 + right.length = m →
      (∀ a ∈ left, 0 < a) → (∀ a ∈ right, 0 < a) →
      cap ≤ L → 2*d < (left ++ L :: right).sum →
      gap (word start (left ++ L :: right)) 4 d ≤
        gap (word start (left ++ (L+1) :: right)) 4 d)
    (base : ∀ ls : List Nat, ls.length = m → (∀ a ∈ ls, 0 < a ∧ a ≤ cap) →
      2*d < ls.sum → 0 ≤ gap (word start ls) 4 d)
    (ls : List Nat) (hlen : ls.length = m) (hpos : ∀ a ∈ ls, 0 < a)
    (hp : 2*d < ls.sum) : 0 ≤ gap (word start ls) 4 d := by
  generalize hs : ls.sum = n at hp
  induction n using Nat.strong_induction_on generalizing ls with
  | h n ih =>
    by_cases small : ∀ a ∈ ls, a ≤ cap
    · apply base ls hlen (fun a ha => ⟨hpos a ha, small a ha⟩)
      omega
    by_cases middle : n = 2*d+1
    · rw [midpoint_gap _ _ d (by simp [hs, middle])]
    push Not at small
    obtain ⟨a, ha, hlong⟩ := small
    obtain ⟨left, right, rfl⟩ := List.append_of_mem ha
    have hlen' : left.length + 1 + right.length = m := by
      simp only [List.length_append,List.length_cons] at hlen
      omega
    let shorter := left ++ (a-1) :: right
    have htotal : shorter.sum + 1 = n := by
      simp [shorter, List.sum_append] at hs ⊢
      omega
    have hproper : 2*d < shorter.sum := by omega
    have nonneg : 0 ≤ gap (word start shorter) 4 d := by
      apply ih shorter.sum (by omega) shorter
      · simpa [shorter] using hlen
      · intro j hj
        simp only [shorter, List.mem_append, List.mem_cons] at hj
        rcases hj with hj | rfl | hj
        · exact hpos j (by simp [hj])
        · omega
        · exact hpos j (by simp [hj])
      · rfl
      · exact hproper
    have step := growth left right (a-1) hlen'
      (fun j hj => hpos j (by simp [hj])) (fun j hj => hpos j (by simp [hj]))
      (by omega) hproper
    rw [Nat.sub_add_cancel (show 1 ≤ a by omega)] at step
    exact nonneg.trans step

/-- Without any unproved slope hypothesis, the established long-run theorem
gives the cap (d+1) for any number of alternating runs. -/
theorem reduce_long_runs (start : Bool) (d m : Nat)
    (base : ∀ ls : List Nat, ls.length = m → (∀ a ∈ ls, 0 < a ∧ a ≤ d+1) →
      2*d < ls.sum → 0 ≤ gap (word start ls) 4 d)
    (ls : List Nat) (hlen : ls.length = m) (hpos : ∀ a ∈ ls, 0 < a)
    (hp : 2*d < ls.sum) : 0 ≤ gap (word start ls) 4 d := by
  refine reduce_to_capped_profiles start d (d+1) m (by omega) ?_ base ls hlen hpos hp
  intro left right L _ _ _ hL hlen
  rw [word_split, word_split]
  apply monotone_cutoff_four _ _ _ L d hL
  rwa [← word_split, word_length]

/-- Every nonempty linear word admits positive alternating run lengths. -/
theorem word_of_cons (b : Bool) (xs : List Bool) :
    ∃ L ls : List Nat, L.length = 1 ∧
      (∀ a ∈ L ++ ls, 0 < a) ∧ word b (L ++ ls) = b :: xs := by
  suffices h : ∃ (l : Nat) (ls : List Nat), (∀ a ∈ ls, 0 < a) ∧
      word b ((l+1) :: ls) = b :: xs by
    obtain ⟨l, ls, hpos, he⟩ := h
    exact ⟨[l+1], ls, rfl, by simpa using hpos, he⟩
  induction xs generalizing b with
  | nil => exact ⟨0, [], by simp, rfl⟩
  | cons c tail ih =>
    obtain ⟨l, ls, hpos, he⟩ := ih c
    by_cases same : b = c
    · subst c
      refine ⟨l+1, ls, hpos, ?_⟩
      rw [← he]
      simp only [word, List.replicate_succ, List.cons_append]
    · have other : (!b) = c := by cases b <;> cases c <;> simp_all
      refine ⟨0, (l+1)::ls, by simpa using hpos, ?_⟩
      change b :: word (!b) ((l+1)::ls) = b :: c :: tail
      rw [other,he]

private theorem first_true (xs : List Bool) (h : true ∈ xs) :
    ∃ l ys, xs = List.replicate l false ++ true :: ys := by
  induction xs with
  | nil => simp at h
  | cons b xs ih =>
    cases b with
    | true => exact ⟨0,xs,rfl⟩
    | false =>
      obtain ⟨l, ys, he⟩ := ih (by simpa using h)
      exact ⟨l+1, ys, by simp [he, List.replicate_succ]⟩

private theorem last_replicate (b : Bool) (i : Nat) :
    (List.replicate (i+1) b).getLast? = some b := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.replicate_succ, List.getLast?_cons]
    simp [ih]

/-- A nonconstant list can be rotated to begin with one and end with zero.
The even-cutoff gap and the length are preserved. -/
theorem rotate_to_one_zero (xs : List Bool) (hOne : true ∈ xs) (hZero : false ∈ xs)
    (d : Nat) : ∃ ys : List Bool, ys.length = xs.length ∧
      ys.head? = some true ∧ ys.getLast? = some false ∧ gap ys 4 d = gap xs 4 d := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hZero
  let z := b ++ a ++ [false]
  have hz : z = b ++ (a ++ [false]) := List.append_assoc _ _ _
  have hlast : z.getLast? = some false := by simp [z]
  have hone : true ∈ z := by
    simpa [z, or_comm, or_left_comm] using hOne
  obtain ⟨i, tail, ht⟩ := first_true z hone
  let out := (true :: tail) ++ List.replicate i false
  refine ⟨out, ?_, by simp [out], ?_, ?_⟩
  · have := congrArg List.length ht
    simp [z, out] at this ⊢
    omega
  · cases i with
    | zero => simpa [ht, out] using hlast
    | succ i =>
      change ((true :: tail) ++ List.replicate (i+1) false).getLast? = some false
      rw [List.getLast?_append_of_ne_nil _ (by simp), last_replicate]
  · rw [show out = (true :: tail) ++ _ from rfl, gap_append_comm _ _ _ _ (by decide), ← ht, hz,
        gap_append_comm b _ 4 d (by decide)]
    simp [List.append_assoc]

/-- The terminal bit of a positive run profile records the parity of its run count. -/
theorem getLast_word (b : Bool) (ls : List Nat) (hn : ls ≠ [])
    (hp : ∀ l ∈ ls, 0 < l) :
    (word b ls).getLast? = some (if ls.length % 2 = 0 then !b else b) := by
  induction ls generalizing b with
  | nil => contradiction
  | cons l ls ih =>
    have hl := hp l (by simp)
    cases ls with
    | nil =>
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
      simpa [word] using last_replicate b j
    | cons l' ls =>
      have ht := ih (!b) (by simp) (fun j hj => hp j (by simp [hj]))
      have hmod : ((l' :: ls).length+1)%2 = 0 ↔ (l' :: ls).length%2 ≠ 0 := by omega
      rw [List.length_cons, word, List.getLast?_append, ht]
      by_cases h : (l' :: ls).length % 2 = 0
      · rw [if_pos h, if_neg (fun h' => (hmod.mp h') h)]
        simp
      · rw [if_neg h, if_pos (hmod.mpr h)]
        rfl

/-- Positive even run profiles starting at one suffice for arbitrary nonconstant words.
The certificate can therefore ignore odd profiles and the other initial bit. -/
theorem nonconstant_profile (xs : List Bool) (hOne : true ∈ xs) (hZero : false ∈ xs)
    (d : Nat) :
    ∃ ls : List Nat, ls.length % 2 = 0 ∧ (∀ l ∈ ls, 0 < l) ∧
      ls.sum = xs.length ∧ gap (word true ls) 4 d = gap xs 4 d := by
  obtain ⟨ys, hlen, hhead, hlast, hgap⟩ := rotate_to_one_zero xs hOne hZero d
  cases ys with
  | nil => simp at hhead
  | cons b tail =>
    have hb : b = true := by simpa using hhead
    subst b
    obtain ⟨first, rest, hf, hp, he⟩ := word_of_cons true tail
    have hn : first ++ rest ≠ [] := by
      intro h
      have := congrArg List.length h
      simp [hf] at this
    have hm := getLast_word true (first ++ rest) hn hp
    rw [he, hlast] at hm
    have even : (first ++ rest).length % 2 = 0 := by
      simpa using hm.symm
    exact ⟨_, even, hp, by rw [← word_length true, he, hlen], he ▸ hgap⟩

end WangSorting.RunReduction
