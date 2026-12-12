import FixedFour
/-! Independent restatement without the project's volume or sorting definitions. -/
namespace FixedFourReview

def count (n d : ℕ) (y : Fin n → Fin 2) :=
  (Finset.univ.filter (fun x : Fin n → Fin 2 =>
    (Finset.univ.filter (fun i : Fin n =>
      ∃ j : Fin n, j.val = i.val + 1 ∧ x i ≠ x j)).card ≤ 4 ∧
    (Finset.univ.filter (fun i : Fin n => x i ≠ y i)).card ≤ d)).card

theorem direct {n d : ℕ} (hp : 2*d < n) (y : Fin n → Fin 2) :
    count n d y ≤ count n d (fun i =>
      if i.val < (Finset.univ.filter (fun j => y j = 1)).card then 1 else 0) :=
  WangSorting.FixedFour.cutoff_four hp y

#print WangSorting.FixedFour.cutoff_four
#print axioms WangSorting.FixedFour.cutoff_four
#print axioms WangSorting.FixedFour.increment
#print axioms WangSorting.FixedFour.lists
#print axioms FixedFourReview.direct

end FixedFourReview
