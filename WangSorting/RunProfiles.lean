import Mathlib.Data.List.Basic

namespace WangSorting.RunProfiles

/-- A run-length profile, beginning with the specified bit. -/
def word (start : Bool) : List Nat → List Bool
  | [] => []
  | l :: ls => List.replicate l start ++ word (!start) ls

@[simp] theorem word_length (start : Bool) (ls : List Nat) :
    (word start ls).length = ls.sum := by
  induction ls generalizing start with
  | nil => rfl
  | cons L ls ih => simp [word, ih]

end WangSorting.RunProfiles
