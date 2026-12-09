import WangSorting.SixRunFormalRotation
import WangSorting.SixRunFormalConstant
import WangSorting.UpstreamAudit

namespace WangSorting.SixRunFormal
noncomputable section
open WangSorting.TraceBridge WangEight.Words

/-- The sorted center of any word using both colors is dominated by the original
constant-one center for even cutoffs at proper radii. -/
theorem sorted_le_ones (xs : List Bool) (k d : Nat) (hk : k%2=0) (hd : 2*d<xs.length)
    (ht : 0<xs.count true) (hf : 0<xs.count false) :
    WangEight.Original.volume (sortedWord xs).length k d (asWord (sortedWord xs)) ≤
      WangEight.Original.volume xs.length k d (ones xs.length) := by
  obtain ⟨a,ha⟩ : ∃ a, xs.count true=a+1 := ⟨xs.count true-1,by omega⟩
  obtain ⟨b,hb⟩ : ∃ b, xs.count false=b+1 := ⟨xs.count false-1,by omega⟩
  have hl := word_length_counts xs
  have h := sorted_le_constant a b k d hk (by omega)
  dsimp only at h
  have hs : runBits [(true,a+1),(false,b+1)] = sortedWord xs := by simp [runBits,sortedWord,ha,hb]
  let ls := runBits [(true,a+1),(true,b+1)]
  have hn : ls.length=xs.length := by simp [ls,runBits]; omega
  have ho : asWord ls = ones ls.length := by
    funext i
    simp [ls,runBits,asWord,ones]
  change WangEight.Original.volume _ k d _ ≤ WangEight.Original.volume ls.length k d (asWord ls) at h
  have hleft := congrArg (fun ys : List Bool => WangEight.Original.volume ys.length k d (asWord ys)) hs
  have hright := congrArg (fun n : Nat => WangEight.Original.volume n k d (ones n)) hn
  rw [ho,hleft,hright] at h
  exact h

/-- Wang's original constant-center inequality for every cyclic representative of
a six-run center, every even linear variation cutoff, and every proper radius. -/
theorem wang_cyclic_six (u v : List Bool) (a b c d e f k dH : Nat)
    (hw : v++u=runBits (runs a b c d e f)) (hk : k%2=0) (hd : 2*dH<(u++v).length) :
    let xs := u++v
    WangEight.Original.volume xs.length k dH (asWord xs) ≤
      WangEight.Original.volume xs.length k dH (ones xs.length) := by
  dsimp only
  apply le_trans (cyclic_six_run_sorting u v a b c d e f k dH hw hk hd)
  apply sorted_le_ones _ _ _ hk hd
  all_goals
    have counts (c : Bool) : (u++v).count c = (v++u).count c := by simp [Nat.add_comm]
    rw [counts,hw]
    simp [runs,runBits,List.count_replicate]

end
end WangSorting.SixRunFormal

namespace OMA.S_mo_491521

/-- Six arbitrary positive circular runs, using precisely the upstream definition of volume. -/
theorem sixCircularRunsEvenCutoff (u v : List Bool) (a b c d e f k dH : Nat)
    (hw : v++u=WangSorting.TraceBridge.runBits (WangSorting.SixRunFormal.runs a b c d e f))
    (hk : k%2=0) (hd : 2*dH<(u++v).length) :
    volume (u++v).length k dH (WangSorting.asWord (u++v)) ≤
      volume (u++v).length k dH (fun _ => 1) :=
  WangSorting.SixRunFormal.wang_cyclic_six u v a b c d e f k dH hw hk hd

end OMA.S_mo_491521
