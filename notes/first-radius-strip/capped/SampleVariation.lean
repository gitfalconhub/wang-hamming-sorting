import Mathlib.Tactic

namespace WangSorting.SampleVariation

/-- The variation of a list of bits preceded by a fixed initial bit. -/
def changesFrom (old : Bool) : List Bool → Nat
  | [] => 0
  | bit :: rest => (if old = bit then 0 else 1) + changesFrom bit rest

def linearChanges : List Bool → Nat
  | [] => 0
  | bit :: rest => changesFrom bit rest

def circularChanges : List Bool → Nat
  | [] => 0
  | bit :: rest => changesFrom bit (rest ++ [bit])

private theorem prepend_between (old bit : Bool) (rest : List Bool) :
    changesFrom old rest ≤ changesFrom old (bit :: rest) := by
  cases rest with
  | nil => simp [changesFrom]
  | cons next rest =>
    cases old <;> cases bit <;> cases next <;> simp [changesFrom] <;> omega

theorem changesFrom_sublist_le {xs ys : List Bool} (sub : xs.Sublist ys) (old : Bool) :
    changesFrom old xs ≤ changesFrom old ys := by
  induction sub generalizing old with
  | slnil => rfl
  | cons bit sub ih => exact (ih old).trans (prepend_between old bit _)
  | cons_cons bit sub ih => simpa only [changesFrom] using Nat.add_le_add_left (ih bit) _

private theorem linear_prepend_le (bit : Bool) (rest : List Bool) :
    linearChanges rest ≤ linearChanges (bit :: rest) := by
  cases rest with
  | nil => simp [linearChanges, changesFrom]
  | cons next rest => simp [linearChanges, changesFrom]

/-- Keeping a subsequence cannot introduce new linear changes. -/
theorem linearChanges_sublist_le {xs ys : List Bool} (sub : xs.Sublist ys) :
    linearChanges xs ≤ linearChanges ys := by
  induction sub with
  | slnil => rfl
  | cons bit sub ih => exact ih.trans (linear_prepend_le bit _)
  | cons_cons bit sub ih => exact changesFrom_sublist_le sub bit

private theorem change_final (old next final : Bool) (rest : List Bool) :
    changesFrom old (rest ++ [final]) ≤
      changesFrom old (rest ++ [next]) + (if next = final then 0 else 1) := by
  induction rest generalizing old with
  | nil => cases old <;> cases next <;> cases final <;> decide
  | cons b rest ih =>
    simp only [List.cons_append, changesFrom]
    have bound := ih b
    omega

private theorem circular_prepend_le (bit : Bool) (rest : List Bool) :
    circularChanges rest ≤ circularChanges (bit :: rest) := by
  cases rest with
  | nil => simp [circularChanges, changesFrom]
  | cons next rest =>
    have bound := change_final next bit next rest
    simp only [circularChanges, List.cons_append, changesFrom] at *
    omega

/-- Keeping a subsequence cannot introduce new circular changes. -/
theorem circularChanges_sublist_le {xs ys : List Bool} (sub : xs.Sublist ys) :
    circularChanges xs ≤ circularChanges ys := by
  induction sub with
  | slnil => rfl
  | cons bit sub ih => exact ih.trans (circular_prepend_le bit _)
  | cons_cons bit sub ih => exact changesFrom_sublist_le (sub.append_right [bit]) bit

/-- Pick the matching color if it occurs in a candidate block. -/
def matchingSample (color : Bool) (block : List Bool) : Bool :=
  if color ∈ block then color else !color

theorem matchingSample_mem (color : Bool) (block : List Bool) (nonempty : block ≠ []) :
    matchingSample color block ∈ block := by
  by_cases found : color ∈ block
  · simp [matchingSample, found]
  · obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil nonempty
    have first_mem : first ∈ first :: rest := by simp
    have unlike : first ≠ color := fun same => found (same ▸ first_mem)
    have equal : first = !color := by cases first <;> cases color <;> simp_all
    rw [matchingSample, if_neg found, ← equal]
    exact first_mem

/-- The weighted mismatch of the chosen bit can be charged to the
    mismatches in the original candidate block. -/
theorem matchingSample_cost (color : Bool) (block : List Bool) :
    (if matchingSample color block = color then 0 else block.length) ≤
      (block.filter (fun bit => bit != color)).length := by
  by_cases found : color ∈ block
  · simp [matchingSample, found]
  · have unchanged : block.filter (fun bit => bit != color) = block := by
      apply List.filter_eq_self.mpr
      intro bit belongs
      have unlike : bit ≠ color := fun same => found (same ▸ belongs)
      simp [unlike]
    rw [unchanged]
    split_ifs <;> omega

/-- Matching representatives chosen separately in nonempty blocks form a
    subsequence in the original order. -/
theorem matchingSamples_sublist (blocks : List (Bool × List Bool))
    (nonempty : ∀ block ∈ blocks, block.2 ≠ []) :
    (blocks.map (fun block => matchingSample block.1 block.2)).Sublist
      (blocks.flatMap Prod.snd) := by
  induction blocks with
  | nil => simp
  | cons block blocks ih =>
    have first : [matchingSample block.1 block.2].Sublist block.2 :=
      List.singleton_sublist.mpr (matchingSample_mem _ _ (nonempty _ (by simp)))
    have rest := ih (fun other belongs => nonempty other (by simp [belongs]))
    simpa only [List.map_cons, List.flatMap_cons, List.singleton_append] using first.append rest

/-- A bit contributes one unit if it differs from its reference. -/
def mismatch (pair : Bool × Bool) : Nat := if pair.1 = pair.2 then 0 else 1

private theorem change_le_sample (left right : Bool × Bool) :
    (if left.1 = right.1 then 0 else 1 : Nat) ≤
      (if left.2 = right.2 then 0 else 1 : Nat) + mismatch left + mismatch right := by
  rcases left with ⟨a,b⟩
  rcases right with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem changesFrom_le_sample (start finish : Bool × Bool) (middle : List (Bool × Bool)) :
    changesFrom start.1 (middle.map Prod.fst ++ [finish.1]) ≤
      changesFrom start.2 (middle.map Prod.snd ++ [finish.2]) +
        mismatch start + mismatch finish + 2 * (middle.map mismatch).sum := by
  induction middle generalizing start with
  | nil => simpa [changesFrom] using change_le_sample start finish
  | cons bit middle ih =>
    simp only [List.map_cons, List.cons_append, changesFrom, List.sum_cons]
    have first := change_le_sample start bit
    have rest := ih bit
    omega

/-- Relative to a second circular list, each mismatching site can account
for at most two additional changes. -/
theorem circularChanges_le_sample (pairs : List (Bool × Bool)) :
    circularChanges (pairs.map Prod.fst) ≤
      circularChanges (pairs.map Prod.snd) + 2 * (pairs.map mismatch).sum := by
  cases pairs with
  | nil => simp [circularChanges]
  | cons first rest =>
    simp only [List.map_cons, circularChanges, List.sum_cons]
    have bound := changesFrom_le_sample first first rest
    omega

def mismatchingRun (block : Bool × List Bool) : Bool × Bool :=
  (block.1, matchingSample block.1 block.2)

/-- The center's circular change count is at most the candidate's change
count plus twice the number of fully mismatching center blocks. -/
theorem circularChanges_le_candidate (blocks : List (Bool × List Bool))
    (nonempty : ∀ block ∈ blocks, block.2 ≠ []) :
    circularChanges (blocks.map Prod.fst) ≤
      circularChanges (blocks.flatMap Prod.snd) +
        2 * (blocks.map (mismatch ∘ mismatchingRun)).sum := by
  have squeezed := circularChanges_le_sample (blocks.map mismatchingRun)
  have sampled := circularChanges_sublist_le (matchingSamples_sublist blocks nonempty)
  calc
    circularChanges (blocks.map Prod.fst) ≤ _ := by
      simpa only [List.map_map, Function.comp_def, mismatchingRun] using squeezed
    _ ≤ _ := Nat.add_le_add_right sampled _

/-- Fully mismatching blocks consume their full lengths in the mismatch budget. -/
theorem mismatchingRun_cost (blocks : List (Bool × List Bool)) :
    (blocks.map (fun block => block.2.length * mismatch (mismatchingRun block))).sum ≤
      (blocks.map (fun block => (block.2.filter (fun bit => bit != block.1)).length)).sum := by
  induction blocks with
  | nil => simp
  | cons block blocks ih =>
    simp only [List.map_cons, List.sum_cons]
    refine Nat.add_le_add ?_ ih
    have bound := matchingSample_cost block.1 block.2
    change block.2.length * (if block.1 = matchingSample block.1 block.2 then 0 else 1) ≤ _
    split
    · simp
    · rename_i neq
      have ne := Ne.symm neq
      simpa only [if_neg ne, Nat.mul_one] using bound

#print axioms linearChanges_sublist_le
#print axioms circularChanges_sublist_le
#print axioms matchingSample_cost
#print axioms matchingSamples_sublist
#print axioms circularChanges_le_candidate
#print axioms mismatchingRun_cost

end WangSorting.SampleVariation
