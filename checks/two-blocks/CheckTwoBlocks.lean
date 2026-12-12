import WordDifference

/-! Restate both comparisons as counts of labeled Boolean words with
a bound on adjacent changes. Negative effective radii have value zero. -/
namespace TwoBlockReview
open WangSorting.WordDifference

def count (r h off : ℕ) (u : List Bool) : ℤ :=
  let y : Fin u.length → Fin 2 := fun i => if u[i.val] then 1 else 0
  if off ≤ h then
    ((Finset.univ.filter (fun x : Fin u.length → Fin 2 =>
      (Finset.univ.filter (fun i : Fin u.length => ∃ j : Fin u.length,
        j.val = i.val + 1 ∧ x i ≠ x j)).card ≤ 2*(r+1) ∧
      (Finset.univ.filter (fun i => x i ≠ y i)).card ≤ h-off)).card : ℤ)
  else 0

def raw (r h : ℕ) (u : List Bool) (s : ℕ) : ℤ :=
  count r h 0 (true :: (u ++ (true :: List.replicate (s+2) false))) -
  count r h 1 (u ++ (true :: List.replicate (s+1) false)) -
  count r h 1 (true :: (u ++ List.replicate (s+1) false)) +
  count r h 2 (u ++ List.replicate s false)

theorem regular (i a j b k s r h : ℕ) (radius : 2*h ≤ i+a+j+b+k+s+2) :
    raw r h (List.replicate i true ++ List.replicate a false ++ List.replicate j true ++
      List.replicate b false ++ List.replicate k true) s ≤
    raw r h (List.replicate (i+j+k) true) (a+b+s) :=
  two_blocks i a j b k s r h radius

theorem balanced (i a j b r h : ℕ) (radius : 2*h ≤ i+a+j+b+2) :
    let v := List.replicate i true ++ List.replicate a false ++ List.replicate j true ++
      List.replicate b false
    count r h 0 (true :: (v ++ [false,true,false])) -
      count r h 1 (v ++ [false,true]) -
      count r h 1 (true :: (v ++ [false])) + count r h 2 v ≤
    raw r h (List.replicate (i+j) true) (a+b) := by
  have e := two_blocks_return i a j b r h radius
  simp only [pattern,List.replicate_zero,List.append_nil] at e
  exact e

end TwoBlockReview
