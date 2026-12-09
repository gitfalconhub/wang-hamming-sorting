import WangSorting.CoreCertificatePacking

namespace WangSorting.Reflection

open WangEight.Words WangSorting.Flips

/-- Place the larger bit in the chosen half of each reflected pair. -/
def polarize {n : Nat} [NeZero n] (axis : Fin n) (half : Fin n → Bool) (y : Word n) :
    Word n := fun i =>
  if half i then max (y i) (y (axis-i)) else min (y i) (y (axis-i))

private def first : List Bool :=
  [true,false,true,false,false,false,false,false,true,false,false,false,false,false]

private def second : List Bool :=
  [false,false,true,true,false,false,false,false,true,false,false,false,false,false]

/-- A reflection can reduce cyclic changes from six to four and still lose
three admissible words at proper radius six. This rules out monotonicity for
every such reflection. -/
theorem strict_change_witness :
    ∃ y : Word 14, let z := polarize 3 (fun i => decide (2 ≤ i.val ∧ i.val ≤ 8)) y
      (marks y).card = 6 ∧ (marks z).card = 4 ∧
        WangEight.Original.volume 14 4 6 y = 910 ∧
        WangEight.Original.volume 14 4 6 z = 907 := by
  refine ⟨asWord first, ?_⟩
  dsimp only
  have he : polarize 3 (fun i : Fin 14 => decide (2 ≤ i.val ∧ i.val ≤ 8))
      (asWord first) = asWord second := by
    funext i
    fin_cases i <;> decide +kernel
  rw [he]
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩
  · exact (CoreCertificate.volume_eq first (by decide) 4 6 (by decide)).symm.trans
      (by decide +kernel)
  · exact (CoreCertificate.volume_eq second (by decide) 4 6 (by decide)).symm.trans
      (by decide +kernel)

end WangSorting.Reflection
