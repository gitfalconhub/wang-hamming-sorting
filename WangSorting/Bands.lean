import WangSorting.Walk

namespace WangSorting

/-- The displacement of a list of unit steps (a one steps down). -/
private def disp (xs : List Bool) : Int :=
  (xs.count false : Int) - (xs.count true : Int)

private def step (s : Int) (e : Bool) : Int := if e then s - 1 else s + 1

private theorem end_cons (s : Int) (e : Bool) (xs : List Bool) :
    s + disp (e :: xs) = step s e + disp xs := by
  cases e <;> simp [disp, step] <;> omega

private def inside (L U s : Int) : Int := if L < s ∧ s < U then 1 else 0

private def potential (L U s : Int) : Int := min (max (2*s) (2*L+1)) (2*U-1)

/-- Traversing an edge contributes the two interior indicators of its ends. -/
private def energy (L U s : Int) : List Bool → Int
  | [] => 0
  | e :: xs => inside L U s + inside L U (step s e) + energy L U (step s e) xs

private theorem rising (L U s : Int) :
    potential L U (s+1) - potential L U s = inside L U s + inside L U (s+1) := by
  unfold potential inside
  simp only [min_def, max_def]
  split_ifs <;> omega

private theorem inside_range (L U s : Int) : 0 ≤ inside L U s ∧ inside L U s ≤ 1 := by
  unfold inside
  split <;> omega

private theorem edge_bounds (L U s : Int) (e : Bool) :
    potential L U (step s e) - potential L U s ≤ inside L U s + inside L U (step s e) ∧
    potential L U s - potential L U (step s e) ≤ inside L U s + inside L U (step s e) := by
  cases e
  · simp only [step, Bool.false_eq_true, ↓reduceIte]
    have := rising L U s
    have := inside_range L U s
    have := inside_range L U (s+1)
    omega
  · simp only [step, ↓reduceIte]
    have hh := rising L U (s-1)
    rw [Int.sub_add_cancel] at hh
    have := inside_range L U s
    have := inside_range L U (s-1)
    omega

private theorem energy_bounds (L U s : Int) (xs : List Bool) :
    potential L U (s + disp xs) - potential L U s ≤ energy L U s xs ∧
    potential L U s - potential L U (s + disp xs) ≤ energy L U s xs ∧
    energy L U s xs ≤ 2*(xs.length : Int) := by
  induction xs generalizing s with
  | nil => simp [disp, energy]
  | cons e xs ih =>
    rw [end_cons]
    simp only [energy, List.length_cons, Nat.cast_add, Nat.cast_one]
    have := ih (step s e)
    have := edge_bounds L U s e
    have := inside_range L U s
    have := inside_range L U (step s e)
    omega

private theorem energy_visits (L U s : Int) (xs : List Bool) :
    energy L U s xs = 2*(bandVisits L U (heightsFrom s xs) : Int)
      + inside L U (s+disp xs) - inside L U s := by
  induction xs generalizing s with
  | nil => simp [disp, energy, bandVisits, heightsFrom]
  | cons e xs ih =>
    rw [end_cons]
    have ht := ih (step s e)
    change energy L U (step s e) xs =
      2*((List.filter _ (heightsFrom (step s e) xs)).length : Int)
        + inside L U (step s e + disp xs) - inside L U (step s e) at ht
    simp only [energy, heightsFrom, bandVisits, List.filter_cons]
    change _ = 2*((if decide (L < s ∧ s < U) then
      s :: List.filter _ (heightsFrom (step s e) xs) else
      List.filter _ (heightsFrom (step s e) xs)).length : Int) + _ - _
    by_cases hs : L < s ∧ s < U
    · simp [hs, inside] at ht ⊢
      omega
    · simp [hs, inside] at ht ⊢
      omega

private theorem potential_lo {L U s : Int} (h : L < U) (hs : s ≤ L) :
    potential L U s = 2*L+1 := by
  simp only [potential, min_def,max_def]
  split_ifs <;> omega

private theorem potential_hi {L U s : Int} (h : L < U) (hs : U ≤ s) :
    potential L U s = 2*U-1 := by
  simp only [potential, min_def,max_def]
  split_ifs <;> omega

private theorem potential_mid {L U s : Int} (hs : L < s ∧ s < U) :
    potential L U s = 2*s := by
  simp only [potential, min_def,max_def]
  split_ifs <;> omega

private theorem potential_floor {L U s : Int} (h : L < U) :
    2*L+1 ≤ potential L U s := by
  simp only [potential, min_def,max_def]
  split_ifs <;> omega

/-- A walk either pays for a trip to one barrier, or spends its entirety inside. -/
private theorem barrier_trichotomy (L U : Int) (h : L < U) (s : Int) (xs : List Bool) :
    potential L U s + potential L U (s+disp xs) - 2*(2*L+1) ≤ energy L U s xs ∨
    2*(2*U-1) - potential L U s - potential L U (s+disp xs) ≤ energy L U s xs ∨
    (L < s ∧ s < U ∧ energy L U s xs = 2*(xs.length : Int)) := by
  induction xs generalizing s with
  | nil =>
    simp only [disp, List.count_nil, Nat.cast_zero, sub_self, add_zero, energy,
      List.length_nil, mul_zero]
    by_cases low : s ≤ L
    · left; rw [potential_lo h low]; omega
    by_cases high : U ≤ s
    · right; left; rw [potential_hi h high]; omega
    · right; right; simp [lt_of_not_ge low, lt_of_not_ge high]
  | cons e xs ih =>
    by_cases low : s ≤ L
    · left
      have ht := (energy_bounds L U s (e::xs)).1
      rw [potential_lo h low] at ht ⊢
      omega
    by_cases high : U ≤ s
    · right; left
      have ht := (energy_bounds L U s (e::xs)).2.1
      rw [potential_hi h high] at ht ⊢
      omega
    rw [end_cons]
    simp only [energy, List.length_cons, Nat.cast_add, Nat.cast_one]
    have he := edge_bounds L U s e
    rcases ih (step s e) with hlo | hhi | ⟨h1,h2,ht⟩
    · left; omega
    · right; left; omega
    · right; right
      have hs : L < s ∧ s < U := by omega
      simp [inside, hs, h1, h2, ht]
      omega

private theorem down_then (L U s : Int) (n : Nat) (xs : List Bool) :
    energy L U s (List.replicate n true ++ xs) =
      potential L U s - potential L U (s-(n:Int)) + energy L U (s-(n:Int)) xs := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, energy, step, ↓reduceIte, Nat.cast_succ]
    rw [ih]
    have hh := rising L U (s-1)
    rw [Int.sub_add_cancel] at hh
    have hs : s-1-(n:Int) = s-((n:Int)+1) := by omega
    rw [hs]
    omega

private theorem up_only (L U s : Int) (n : Nat) :
    energy L U s (List.replicate n false) = potential L U (s+(n:Int)) - potential L U s := by
  induction n generalizing s with
  | zero => simp [energy]
  | succ n ih =>
    simp only [List.replicate_succ, energy, step, Bool.false_eq_true, ↓reduceIte, Nat.cast_succ]
    rw [ih]
    have hh := rising L U s
    have hs : s+1+(n:Int) = s+((n:Int)+1) := by omega
    rw [hs]
    omega

private theorem energy_sorted_le (xs : List Bool) (q h : Int)
    (hw : xs.count true ≤ xs.count false) (hh : 0 ≤ h) :
    let L := h-q
    let U := disp xs+h+q
    energy L U 0 (List.replicate (xs.count true) true ++ List.replicate (xs.count false) false)
      ≤ energy L U 0 xs := by
  let L := h-q
  let U := disp xs+h+q
  let w : Int := xs.count true
  let z : Int := xs.count false
  let sorted := List.replicate (xs.count true) true ++ List.replicate (xs.count false) false
  change energy L U 0 sorted ≤ energy L U 0 xs
  have hw0 : 0 ≤ w := by dsimp [w]; omega
  have hb : 0 ≤ disp xs := by unfold disp; omega
  have hcount : xs.count true + xs.count false = xs.length := by
    clear hw hb
    induction xs with
    | nil => simp
    | cons e xs ih =>
      cases e <;> simp_all <;> omega
  have hlen : sorted.length = xs.length := by simpa [sorted] using hcount
  have ht : energy L U 0 sorted =
      potential L U 0 + potential L U (disp xs) - 2*potential L U (-w) := by
    simp only [sorted, down_then, up_only, zero_sub]
    change _ - _ + (potential L U (-w+z) - _) = _
    have hd : -w+z = disp xs := by dsimp [disp,w,z]; omega
    rw [hd]
    dsimp [w]
    omega
  by_cases order : L < U
  · by_cases low : 0 ≤ L
    · have h0 := potential_lo order low
      have hw := potential_lo (s := -w) order (by omega)
      have ep := (energy_bounds L U 0 xs).1
      simp only [zero_add] at ep
      omega
    · have hbU : disp xs < U := by dsimp [L,U] at low ⊢; omega
      have h0 := potential_mid (L := L) (U := U) (s := 0) (by omega)
      have he := potential_mid (L := L) (U := U) (s := disp xs) (by omega)
      have hf := potential_floor (s := -w) order
      have hLU : L+U = disp xs+2*h := by dsimp [L,U]; omega
      have tr := barrier_trichotomy L U order 0 xs
      simp only [zero_add] at tr
      rcases tr with hlo | hhi | ⟨_,_,full⟩
      · omega
      · omega
      · have hm := (energy_bounds L U 0 sorted).2.2
        rw [hlen] at hm
        omega
  · have fixed (x : Int) : potential L U x = 2*U-1 := by
      simp only [potential, min_def,max_def]
      split_ifs <;> omega
    rw [ht, fixed, fixed, fixed]
    have hb := (energy_bounds L U 0 xs).1
    rw [fixed, fixed] at hb
    omega

/-- For each of the two insertion offsets, sorting the down-steps first minimizes
the number of boundary visits in the open failure band. -/
theorem bandVisits_sorted_le (xs : List Bool) (q h : Int)
    (hw : xs.count true ≤ xs.count false) (hh : h = 0 ∨ h = 1) :
    let L := h-q
    let U := (xs.count false : Int)-(xs.count true : Int)+h+q
    bandVisits L U (heightsFrom 0
      (List.replicate (xs.count true) true ++ List.replicate (xs.count false) false)) ≤
    bandVisits L U (heightsFrom 0 xs) := by
  let L := h-q
  let U := disp xs+h+q
  let sorted := List.replicate (xs.count true) true ++ List.replicate (xs.count false) false
  change bandVisits L U (heightsFrom 0 sorted) ≤ bandVisits L U (heightsFrom 0 xs)
  have hd : disp sorted = disp xs := by
    simp [disp, sorted, List.count_replicate]
  have hs := energy_sorted_le xs q h hw (by omega)
  change energy L U 0 sorted ≤ energy L U 0 xs at hs
  rw [energy_visits, energy_visits, hd] at hs
  omega

end WangSorting
