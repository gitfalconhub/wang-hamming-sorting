import WangSorting.MarkedRuns

namespace WangSorting.LowerRadiusTransfer
open WangEight.Words MarkedRuns SecondBoundary.MarkedPrefixes SecondBoundary.ListSplit

/-- Five proper middle widths, skipping inadmissible zero or negative tails,
and one slope suffice for the all-padding statement in ordinary volumes. -/
theorem five_widths {l r} (B : Marked l r) (p E d : ℕ) (margin : ℤ)
    (pos : 0 < (oldBits B).count true)
    (len : l+(r+1)+1=2*p+E) (rad : d+2=p+E)
    (changes : 2*p ≤ jumps (bits (@pack l r B))+2)
    (initial : ∀ M, 0 < M → E ≤ M+2 → M ≤ E+2 → margin ≤ gain B d M)
    (slope : gain B d (E+2) ≤ gain B d (E+3))
    (M : ℕ) (tail : 0<M) (proper : 2*d < l+(r+1)+M) :
    margin ≤ gain B d M := by
  have cap := run_bound B p E (d+1) len (by omega) changes
  have mono (t : ℕ) : gain B d (E+2+t) ≤ gain B d (E+2+t+1) := by
    induction t with
    | zero => exact slope
    | succ t ih =>
      have step := gain_affine B d (E+2+t) pos cap (by omega) (by omega) (by omega)
      change gain B d (E+2+t+1) ≤ gain B d (E+2+t+2)
      omega
  by_cases low : M ≤ E+2
  · exact initial M tail (by omega) low
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show E+2 ≤ M by omega)
  clear tail proper low
  induction k with
  | zero => exact initial _ (by omega) (by omega) (by omega)
  | succ k ih => exact ih.trans (mono k)

end WangSorting.LowerRadiusTransfer
