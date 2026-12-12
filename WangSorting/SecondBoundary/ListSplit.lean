import WangSorting.SecondBoundary.WordBridge

namespace WangSorting.SecondBoundary.ListSplit

open Finset WangEight.Words _root_.WangSorting.SecondBoundary.WordBridge

def bits {n} (B : Fin n → Bool) : Word n :=
  fun i => if B i then 1 else 0

private theorem shell_congr {n m} (k h : ℕ) (x : Word n) (y : Word m)
    (len : n=m) (same : ∀ j, x (Fin.cast len.symm j)=y j) : shell k h x=shell k h y := by
  cases len
  exact congrArg (shell k h) (funext same)

/-- Express a shell at a list-valued core and actual zero tail as a sum
over literal prefix words. The original and grouped word each admit this
decomposition after choosing their respective split points. -/
theorem append_zero_shell {a b} (B : Fin (a+1) → Bool) (k h : ℕ) (even : k%2=0) :
    shell k h (asWord (List.ofFn B ++ List.replicate (b+1) false)) =
      ∑ p : Word (a+1), suffixCount p (bits B) b k h := by
  let xs := List.ofFn B ++ List.replicate (b+1) false
  have len : xs.length = (a+1)+(b+1) := by simp only [xs,List.length_append,List.length_replicate,List.length_ofFn]
  have point (j : Fin ((a+1)+(b+1))) :
      asWord xs (Fin.cast len.symm j) = join (bits B,(fun _ : Fin (b+1) => 0)) j := by
    induction j using Fin.addCases with
    | left i =>
      have hi : (Fin.castAdd (b+1) i).val < (List.ofFn B).length := by simpa using i.isLt
      dsimp only [asWord,xs,Fin.cast]
      rw [List.getElem_append_left hi,List.getElem_ofFn]
      simp [join,bits]
    | right i =>
      have hi : (List.ofFn B).length ≤ (Fin.natAdd (a+1) i).val := by simp
      dsimp only [asWord,xs,Fin.cast]
      rw [List.getElem_append_right hi]
      simp [join]
  exact (shell_congr k h _ _ len point).trans (shell_split _ _ _ even)

end WangSorting.SecondBoundary.ListSplit
