import Mathlib.Data.List.Sublists
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

namespace WangSorting

/-- A boundary pair qualifies if either orientation of its circular arc is close. -/
def score (b q s : Int) : Nat := if s ≤ -q ∨ b + q ≤ s then 1 else 0

def fromHits (b q x : Int) (ys : List Int) : Nat :=
  (ys.map (fun y => score b q (y - x))).sum

/-- Count unordered pairs, with their orientation given by their order in the list. -/
def pairCount (b q : Int) : List Int → Nat
  | [] => 0
  | x :: xs => fromHits b q x xs + pairCount b q xs

def pairValue (b q : Int) : List Int → Nat
  | [x,y] => score b q (y-x)
  | _ => 0

private def oneValue (f : Int → Nat) : List Int → Nat
  | [y] => f y
  | _ => 0

private theorem sum_sublists_cons (xs : List Int) (a : Int) (f : List Int → Nat) :
    ((a :: xs).sublists.map f).sum =
      (xs.sublists.map f).sum + (xs.sublists.map (fun ys => f (a::ys))).sum := by
  simpa [List.map_append, List.sum_append, Function.comp_def] using
    ((List.sublists_cons_perm_append a xs).map f).sum_eq

theorem empty_sublists_sum (f : Nat) (xs : List Int) :
    (xs.sublists.map (fun ys => if ys = [] then f else 0)).sum = f := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [sum_sublists_cons, ih]
    simp

private theorem singleton_sum (f : Int → Nat) (xs : List Int) :
    (xs.sublists.map (oneValue f)).sum = (xs.map f).sum := by
  induction xs with
  | nil => simp [oneValue]
  | cons a xs ih =>
    rw [sum_sublists_cons, ih]
    have h : (fun ys => oneValue f (a :: ys)) =
        (fun ys : List Int => if ys = [] then f a else 0) := by
      funext ys; cases ys with
      | nil => rfl
      | cons x ys => cases ys <;> rfl
    simp [h,empty_sublists_sum, Nat.add_comm]

theorem pairCount_eq_sublists (b q : Int) (xs : List Int) :
    pairCount b q xs = (xs.sublists.map (pairValue b q)).sum := by
  induction xs with
  | nil => simp [pairCount, pairValue]
  | cons a xs ih =>
    rw [sum_sublists_cons, pairCount, ih]
    have h : (fun ys => pairValue b q (a::ys)) = oneValue (fun y => score b q (y-a)) := by
      funext ys
      cases ys with
      | nil => rfl
      | cons y ys => cases ys <;> rfl
    simp [h, singleton_sum, fromHits, Nat.add_comm]

end WangSorting
