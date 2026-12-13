import Mathlib.Tactic

namespace WangSorting

/-- Heights of the boundaries before each step, starting at `s`. A one steps down. -/
def heightsFrom (s : Int) : List Bool → List Int
  | [] => []
  | e :: xs => s :: heightsFrom (if e then s - 1 else s + 1) xs

/-- The number of boundary heights strictly inside the specified interval. -/
def bandVisits (L U : Int) (xs : List Int) : Nat :=
  (xs.filter (fun s => decide (L < s ∧ s < U))).length

end WangSorting
