import WangSorting.Insertion

namespace WangSorting.SecondBoundary.TripleSorting

def count01 : List Bool → ℕ
  | [] => 0
  | false :: xs => count01 xs + xs.count true
  | true :: xs => count01 xs

def count101 : List Bool → ℕ
  | [] => 0
  | false :: xs => count101 xs
  | true :: xs => count101 xs + count01 xs

theorem swap01 (l r : List Bool) :
    count01 (l++false::true::r) = count01 (l++true::false::r)+1 := by
  induction l with
  | nil => simp [count01,Nat.add_assoc]
  | cons v l ih =>
    cases v <;> simp [count01,List.count_append,ih]
    omega

theorem swap101 (l r : List Bool) :
    (count101 (l++false::true::r) : ℤ) - count101 (l++true::false::r) =
      (l.count true : ℤ)-r.count true := by
  induction l with
  | nil => simp [count101,count01]
  | cons v l ih =>
    cases v <;> simp [count101,swap01] <;> omega

private theorem sorted_zero (s t : ℕ) :
    count101 (List.replicate s true ++ List.replicate t false) = 0 ∧
      count01 (List.replicate s true ++ List.replicate t false) = 0 := by
  induction s with
  | zero =>
    simp only [List.replicate_zero,List.nil_append]
    induction t with
    | zero => decide
    | succ t ih => simp [List.replicate_succ,count101,count01,ih.1,ih.2,List.count_replicate]
  | succ s ih => simp [List.replicate_succ,count101,count01,ih.1,ih.2]

theorem count101_sorted (xs : List Bool) : count101 (sortedWord xs) = 0 :=
  (sorted_zero _ _).1

private theorem move_zero {α : Type*} (F : List Bool → α)
    (swap : ∀ l r, F (l++false::true::r) = F (l++true::false::r))
    (l : List Bool) (k : ℕ) (r : List Bool) :
    F (l++false::(List.replicate k true ++ r)) =
      F (l++List.replicate k true ++ false::r) := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ,List.cons_append]
    rw [swap]
    simpa [List.append_assoc] using ih (l++[true])

/-- Adjacent 01 swaps connect a binary word with its grouped center. -/
theorem invariant_on_sort {α : Type*} (F : List Bool → α)
    (swap : ∀ l r, F (l++false::true::r) = F (l++true::false::r))
    (xs : List Bool) : F xs = F (sortedWord xs) := by
  have withLeft (ys l : List Bool) : F (l++ys) = F (l++sortedWord ys) := by
    induction ys generalizing l with
    | nil => simp [sortedWord]
    | cons b ys ih =>
      have step : F (l++b::ys) = F (l++b::sortedWord ys) := by
        simpa [List.append_assoc] using ih (l++[b])
      rw [step]
      cases b
      · simpa [sortedWord,List.count_cons,List.replicate_succ,List.append_assoc] using
          move_zero F swap l (ys.count true) (List.replicate (ys.count false) false)
      · simp [sortedWord,List.replicate_succ]
  simpa using withLeft xs []

/-- A doubled polynomial whose adjacent differences are the ones counts
on either side has exactly sixteen times the 101 excess at every word. -/
theorem swap_to_grouped (P : List Bool → ℤ)
    (swap : ∀ l r, P (l++false::true::r)-P (l++true::false::r) =
      16*((l.count true:ℤ)-r.count true)) (xs : List Bool) :
    P xs-P (sortedWord xs) = 16*(count101 xs:ℤ) := by
  let F := fun l => P l - 16*(count101 l : ℤ)
  have stable (l r : List Bool) : F (l++false::true::r)=F (l++true::false::r) := by
    dsimp only [F]
    linarith [swap l r,swap101 l r]
  have eq := invariant_on_sort F stable xs
  dsimp only [F] at eq
  rw [count101_sorted] at eq
  push_cast at eq
  linarith

end WangSorting.SecondBoundary.TripleSorting
