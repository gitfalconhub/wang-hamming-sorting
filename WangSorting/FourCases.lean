import WangSorting.FourRadiusTwo
import WangSorting.UpstreamAudit

namespace OMA.S_mo_491521

/-- The cutoff-four comparison through radius two in the original definitions. -/
theorem fixedWeightCutoffFourSmallRadius (n d : Nat) (y : Fin n → Fin 2)
    (hd : 2*d < n) (hsmall : d ≤ 2) :
    volume n 4 d y ≤ volume n 4 d
      (fun i => if i.val < (Finset.univ.filter (fun j => y j = 1)).card then 1 else 0) :=
  WangSorting.wang_sorted_cutoff_four_small_radius hd hsmall y

end OMA.S_mo_491521
