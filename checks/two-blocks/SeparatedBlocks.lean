import BlockLift
import BoxSign

/-! Cumulative coefficient comparisons for at most two separated B blocks,
with arbitrary pads and arbitrary even residual change cutoff 2*r. -/
namespace WangSorting.SeparatedBlocks

open WangSorting.BlockPolynomials WangSorting.IntervalCone WangSorting.RunLift
open WangSorting.BlockLift WangSorting.BoxSign Polynomial

noncomputable section
def t : Poly := X
def z : Poly := C X
def zeros (n : ℕ) := rp false t z n
def ones (n : ℕ) := rp true t z n

def between (x : M Poly) (s : ℕ) :=
  tr (mul (mul (mul (F t z) x) (F t z)) (zeros s))
def last (x : M Poly) := tr (mul (mul (F t z) x) (G t z))
def regularWord (i a j b k : ℕ) :=
  mul (mul (mul (mul (zeros i) (ones a)) (zeros j)) (ones b)) (zeros k)
def returnWord (i a j b : ℕ) :=
  mul (mul (mul (zeros i) (ones a)) (zeros j)) (ones b)

theorem regular (i a j b k s r h : ℕ) (radius : 2*h ≤ i+a+j+b+k+s+2) :
    box r h (between (regularWord i a j b k) s) ≤
      box r h (between (zeros (i+j+k)) (a+b+s)) := by
  have g := regular_lift t z i a j b k s
  simp only [eight,assoc] at g
  apply WangSorting.BoxSign.compare _ _ _ _ _ radius
  simp only [between,regularWord,zeros,ones,rp_add,assoc]
  exact g

theorem balanced (i a j b r h : ℕ) (radius : 2*h ≤ i+a+j+b+2) :
    box r h (last (returnWord i a j b)) ≤
      box r h (between (zeros (i+j)) (a+b)) := by
  have g := balanced_lift t z i a j b
  simp only [six,assoc] at g
  apply WangSorting.BoxSign.compare_one _ _ _ _ _ radius
  simp only [between,last,returnWord,zeros,ones,rp_add,assoc]
  exact g

end

end WangSorting.SeparatedBlocks
