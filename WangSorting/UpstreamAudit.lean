import WangSorting.Theorem

/-!
A standalone adapter to the counting definitions in Left to Solve's statement
`statements/mo-491521.lean`, contributed by @sarrazola. The two definitions
below are copied from upstream Git blob c4fcd8cc742fbf01d0e4f33ac09c68ad03920add.
The Apache-2.0 license and upstream notice are in `third_party/left-to-solve/`.

The target spells out Remark 4 of Hailin Wang's MathOverflow question 491521
at cutoff two. The number of ones in the original center determines the length
of the initial block of ones in the sorted center.
-/

namespace OMA.S_mo_491521

/-- `‖∇x‖₀`: the number of positions `i` (with `i + 1 < n`) where `x (i + 1) - x i ≠ 0`. -/
def jumps {n : ℕ} (x : Fin n → Fin 2) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => ∃ j : Fin n, j.val = i.val + 1 ∧ x i ≠ x j)).card

/-- `#{x ∈ {0,1}^n : ‖∇x‖₀ ≤ k, H(x, y) ≤ d}`. -/
def volume (n k d : ℕ) (y : Fin n → Fin 2) : ℕ :=
  (Finset.univ.filter (fun x : Fin n → Fin 2 => jumps x ≤ k ∧ hammingDist x y ≤ d)).card

/-- The exact fixed-weight sorting statement at cutoff two in Wang's Remark 4. -/
theorem fixedWeightCutoffTwo (n d : ℕ) (y : Fin n → Fin 2) (hd : 2*d < n) :
    volume n 2 d y ≤ volume n 2 d
      (fun i => if i.val < (Finset.univ.filter (fun j => y j = 1)).card then 1 else 0) :=
  WangSorting.wang_sorted_cutoff_two hd y

end OMA.S_mo_491521
