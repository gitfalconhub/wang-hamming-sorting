import WangSorting.SixRunFormalOriginal

namespace WangSorting.SixRunFormal
noncomputable section
open Polynomial Finset WangSorting.TraceBridge WangSorting.SixRun WangSorting.RunDifferences WangEight.Words

theorem four_trace {S : Type*} [CommRing S] (t q : S) (a b c d : Nat) :
    let M := transfer true t q
    let N := transfer false t q
    Matrix.trace (M^(a+1)*M^(c+1)*N^(b+1)*N^(d+1)) -
      Matrix.trace (M^(a+1)*N^(b+1)*M^(c+1)*N^(d+1)) =
    (1-t^2)*t^2*(1-q)^2*(1+q)^2 *
      (fundamental t q (a+1)*fundamental t q (b+1)*fundamental t q (c+1)*fundamental t q (d+1)) := by
  dsimp only
  rw [power_fundamental true t q a,power_fundamental false t q b,
    power_fundamental true t q c,power_fundamental false t q d]
  simp only [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_one,one_mul,
    Matrix.trace_add,Matrix.trace_smul,smul_eq_mul]
  simp [transfer,Matrix.trace,Fin.sum_univ_two]
  ring

/-- The analogous four-run theorem follows from one product of four positive
genuine fundamental polynomials. The starting point may be any cyclic cut. -/
theorem cyclic_four_run_sorting (u v : List Bool) (a b c d k r : Nat)
    (hw : v++u=runBits [(true,a+1),(false,b+1),(true,c+1),(false,d+1)])
    (hk : k%2=0) (hr : 2*r<(u++v).length) :
    let xs := u++v
    WangEight.Original.volume xs.length k r (asWord xs) ≤
      WangEight.Original.volume (sortedWord xs).length k r (asWord (sortedWord xs)) := by
  let w := [(true,a+1),(false,b+1),(true,c+1),(false,d+1)]
  let s := [(true,a+1),(true,c+1),(false,b+1),(false,d+1)]
  have sort (A B C D : Nat) : sortedWord (runBits [(true,A),(false,B),(true,C),(false,D)]) =
      runBits [(true,A),(true,C),(false,B),(false,D)] := by
    simp [runBits,sortedWord,List.count_replicate,-List.replicate_append_replicate,List.replicate_add,List.append_assoc]
  have hs : sortedWord (u++v) = runBits s := by
    have swaps : sortedWord (u++v)=sortedWord (v++u) := by simp [sortedWord,Nat.add_comm]
    rw [swaps,hw]; exact sort _ _ _ _
  have hl : (u++v).length=a+b+c+d+4 := by
    have eq := congrArg List.length hw
    simp [runBits] at eq ⊢; omega
  have hn : 0<(runBits w).length := by simp [w,runBits]
  have hm : 0<(runBits s).length := by simp [s,runBits]
  have hp := good_fundamental (good_fundamental (good_fundamental (good_fundamental
    (good_interval (good_interval (base_good 2 (by decide)) 1) 1) d) c) b) a
  have H := (hp k hk).left r (by omega)
  rw [boxZ_nat] at H
  have replace :
      fundamental T Q (a+1)*(fundamental T Q (b+1)*(fundamental T Q (c+1)*
        (fundamental T Q (d+1)*(interval Q (1+1)*(interval Q (1+1)*baseTerm 2))))) =
      Matrix.trace (runProduct T Q s)-Matrix.trace (runProduct T Q w) := by
    simp only [s,w,runProduct,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    have h := four_trace T Q a b c d
    simp only [mul_assoc] at h
    rw [h]
    unfold baseTerm
    simp only [interval, pow_zero, pow_one, zero_add]
    ring
  rw [replace,map_sub,even_run_volume s hm k r hk,even_run_volume w hn k r hk,sub_nonneg] at H
  dsimp only
  rw [cyclic_cut _ _ _ _ (by omega) hk, hs,hw]
  exact_mod_cast H

/-- Original constant-center comparison for every cut of a four-run word. -/
theorem wang_cyclic_four (u v : List Bool) (a b c d k r : Nat)
    (hw : v++u=runBits [(true,a+1),(false,b+1),(true,c+1),(false,d+1)])
    (hk : k%2=0) (hr : 2*r<(u++v).length) :
    WangEight.Original.volume (u++v).length k r (asWord (u++v)) ≤
      WangEight.Original.volume (u++v).length k r (ones (u++v).length) := by
  apply le_trans (cyclic_four_run_sorting u v a b c d k r hw hk hr)
  apply sorted_le_ones _ _ _ hk hr
  all_goals
    have counts (c : Bool) : (u++v).count c = (v++u).count c := by simp [Nat.add_comm]
    rw [counts,hw]
    simp [runBits,List.count_replicate]

end
end WangSorting.SixRunFormal


namespace OMA.S_mo_491521

/-- The upstream constant-center volume inequality for four circular runs and an even cutoff. -/
theorem fourCircularRunsEvenCutoff (u v : List Bool) (a b c d k r : Nat)
    (hw : v++u=WangSorting.TraceBridge.runBits [(true,a+1),(false,b+1),(true,c+1),(false,d+1)])
    (hk : k%2=0) (hr : 2*r<(u++v).length) :
    volume (u++v).length k r (WangSorting.asWord (u++v)) ≤
      volume (u++v).length k r (fun _ => 1) :=
  WangSorting.SixRunFormal.wang_cyclic_four u v a b c d k r hw hk hr

end OMA.S_mo_491521
