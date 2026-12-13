import ReturnWords

/-! Restate the return comparison as counts of labeled Boolean words with
a bound on adjacent changes. Negative effective radii have value zero. -/
namespace ReturnReview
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

theorem check_return (i a j b k c r h : ℕ)
    (radius : 2*h ≤ i+a+j+b+k+c+2) :
    let v := List.replicate i true ++ List.replicate a false ++ List.replicate j true ++
      List.replicate b false ++ List.replicate k true ++ List.replicate c false
    count r h 0 (true :: (v ++ [false,true,false])) -
      count r h 1 (v ++ [false,true]) -
      count r h 1 (true :: (v ++ [false])) + count r h 2 v ≤
    raw r h (List.replicate (i+j+k) true) (a+b+c) :=
  WangSorting.ThreeReturn.three_blocks_return i a j b k c r h radius

#print check_return
#print axioms check_return
#print axioms WangSorting.ThreeReturn.identity
#print axioms WangSorting.ThreeReturn.sign
#print axioms WangSorting.Crossing.crossing
#print axioms WangSorting.ThreeReturn.three_blocks_return
end ReturnReview
