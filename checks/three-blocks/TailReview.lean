import TailWords
import ReturnReview

namespace ReturnReview
theorem check_tail (a j b k c s r h : ℕ) (radius : 2*h ≤ a+j+b+k+c+s+2) :
    raw r h (List.replicate a false ++ List.replicate j true ++ List.replicate b false ++
      List.replicate k true ++ List.replicate c false) s ≤
    raw r h (List.replicate (j+k) true) (a+b+c+s) :=
  WangSorting.FreeTail.three_blocks_tail a j b k c s r h radius

#print check_tail
#print axioms check_tail
#print axioms WangSorting.FreeTail.three_blocks_tail
#print axioms WangSorting.FreeTail.equality
#print axioms WangSorting.FreeTail.sign
end ReturnReview
