import Mathlib.Data.List.Sublists
import Mathlib.Tactic

/-! Positional sublists and exact occupied supports of ordered pairs of heights. -/
namespace WangEight.Endpoints

/-- The direction of a paired center and its two ordered endpoint heights. -/
def direction (x : ℤ) : ℤ := if x % 2 = 0 then 1 else -1
def pair (x : ℤ) : ℤ × ℤ := (2*x+1-direction x, 2*x+1+direction x)

def endpoints (xs : List ℤ) : List ℤ := xs.flatMap (fun x => [(pair x).1, (pair x).2])

def accept (width : ℕ) (used : ℕ) (z : ℤ) : ℕ :=
  if used % 2 = 0 ∧ used ≤ 6 ∧ |z| ≤ (width : ℤ) then 1 else 0

/-- Visit every positional cut choice, counting equal-valued endpoints separately. -/
def scan (test : ℕ → ℤ → ℕ) : List ℤ → ℕ → ℤ → ℤ → ℕ
  | [], u, _, z => test u z
  | a::ys, u, p, z =>
    scan test ys u p z + scan test ys (u+1) (-p) (z+p*a)

/-- Score one selected positional sublist. -/
def accumulate : List ℤ → ℤ → ℤ → ℤ
  | [], _, z => z
  | a::ys, p, z => accumulate ys (-p) (z+p*a)

private theorem sublists_sum_cons {α : Type*} (a : α) (xs : List α) (f : List α → ℕ) :
    ((a::xs).sublists.map f).sum = (xs.sublists.map f).sum +
      (xs.sublists.map (fun l => f (a::l))).sum := by
  have e := ((List.sublists_cons_perm_append a xs).map f).sum_eq
  simpa only [List.map_append, List.sum_append, List.map_map, Function.comp_def] using e

theorem scan_eq_sublists (test : ℕ → ℤ → ℕ) (ys : List ℤ) (u : ℕ) (p z : ℤ) :
    scan test ys u p z =
      (ys.sublists.map (fun s => test (u+s.length) (accumulate s p z))).sum := by
  induction ys generalizing u p z with
  | nil => simp [scan, accumulate]
  | cons y ys ih =>
    rw [scan, sublists_sum_cons, ih, ih]
    simp only [List.length_cons, accumulate]
    simp only [Nat.add_right_comm u 1, Nat.add_assoc]

/-- Every provided pair must be occupied. The three choices are its left
endpoint, its right endpoint, or both in the original order. -/
def exact (lastCase : ℕ → ℤ → ℤ → ℕ) : List ℤ → ℕ → ℤ → ℤ → ℕ
  | [], u,p,z => lastCase u p z
  | x::xs,u,p,z =>
    exact lastCase xs (u+1) (-p) (z+p*(pair x).1) +
    exact lastCase xs (u+1) (-p) (z+p*(pair x).2) +
    exact lastCase xs (u+2) p (z+p*(pair x).1-p*(pair x).2)

/-- Partition the scan by its occupied pairs. A suffix handles the odd
unpaired position or any other fixed ordered tail. -/
theorem scan_pairs_eq_supports (test : ℕ → ℤ → ℕ) (xs tail : List ℤ) (u : ℕ) (p z : ℤ) :
    scan test (endpoints xs ++ tail) u p z =
      (xs.sublists.map (fun s => exact (scan test tail) s u p z)).sum := by
  induction xs generalizing u p z with
  | nil => simp [endpoints, exact]
  | cons x xs ih =>
    rw [sublists_sum_cons]
    simp only [endpoints, List.flatMap_cons, List.cons_append, List.nil_append] at *
    simp only [scan, neg_neg, exact, List.sum_map_add]
    rw [ih, ih, ih, ih]
    simp only [neg_mul, ←sub_eq_add_neg, show u+1+1 = u+2 by omega]
    omega

end WangEight.Endpoints
