import WangSorting.SixRunFormalTheorem

namespace WangSorting.SixRunFormal
noncomputable section
open WangSorting.TraceBridge WangSorting.RunDifferences

private theorem list_box (xs : List Bool) (k d : Nat) (hn : 0<xs.length) (hk : k%2=0) :
    box k d (Matrix.trace ((xs.map (fun b => transfer b T Q)).prod)) =
    (WangEight.Original.volume xs.length k d (asWord xs) : ℤ) := by
  have all {n : Nat} (y : WangEight.Words.Word n) (hp : 0<n) :
      box k d (polynomial y) = (WangEight.Original.volume n k d y : ℤ) := by
    cases n with
    | zero => omega
    | succ n => exact even_volume_from_trace _ _ _ hk
  simpa only [polynomial,product_asWord] using all (asWord xs) hn

/-- Rotating the input word preserves every original even-cutoff volume. -/
theorem cyclic_cut (u v : List Bool) (k d : Nat) (hn : 0<(u++v).length) (hk : k%2=0) :
    WangEight.Original.volume (u++v).length k d (asWord (u++v)) =
      WangEight.Original.volume (v++u).length k d (asWord (v++u)) := by
  have hm : 0<(v++u).length := by simp_all [Nat.add_comm]
  have h : box k d (Matrix.trace ((((u++v).map (fun b => transfer b T Q)).prod))) =
      box k d (Matrix.trace ((((v++u).map (fun b => transfer b T Q)).prod))) := by
    simp only [List.map_append,List.prod_append]
    rw [Matrix.trace_mul_comm]
  rw [list_box _ _ _ hn hk,list_box _ _ _ hm hk] at h
  exact_mod_cast h

/-- Every cyclic representative of the six-run word satisfies the same ordinary,
fixed-weight comparison, regardless of where its first position is chosen. -/
theorem cyclic_six_run_sorting (u v : List Bool) (a b c d e f k dH : Nat)
    (hw : v++u = runBits (runs a b c d e f)) (hk : k%2=0) (hd : 2*dH<(u++v).length) :
    let xs := u++v
    WangEight.Original.volume xs.length k dH (asWord xs) ≤
      WangEight.Original.volume (sortedWord xs).length k dH (asWord (sortedWord xs)) := by
  dsimp only
  have hl : (u++v).length=(v++u).length := by simp [Nat.add_comm]
  have hs : sortedWord (u++v)=sortedWord (v++u) := by simp [sortedWord,Nat.add_comm]
  rw [cyclic_cut _ _ _ _ (by omega) hk,hs,hw]
  apply six_run_sorting _ _ _ _ _ _ _ _ hk
  rwa [← hw,← hl]

end
end WangSorting.SixRunFormal
