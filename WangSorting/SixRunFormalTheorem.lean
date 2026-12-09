import WangSorting.SixRunFormalAtoms
import WangSorting.SixRunFormalReduction
import WangSorting.SixRunFormalShell

namespace WangSorting.SixRunFormal
noncomputable section
open Polynomial Finset WangSorting.TraceBridge WangSorting.SixRun WangSorting.RunDifferences

private theorem two_good (a b c d e f : Nat) :
    Good (a+b+c+d+e+f+6) (baseTerm 2*neutralTwo Q a b c d e f) := by
  rw [baseTerm, mul_assoc]
  apply good_isolated _ _ (by decide) (pure_two a b c d e f)
  let xs := runBits (runs a b c d e f)
  have hn : xs.length=a+b+c+d+e+f+6 := by simp [xs,runs,runBits]; omega
  rw [← hn]
  have he : (fun z => boxZ 0 z ((1-Q)^2*neutralTwo Q a b c d e f)) = signedGap xs 2 := by
    funext z
    by_cases hz : z<0
    · simp [boxZ,hz,signedGap,signedVolume_neg _ _ hz]
    obtain ⟨r,rfl⟩ : ∃ r : Nat, z=(r:ℤ) := ⟨z.toNat,by omega⟩
    rw [boxZ_nat,original_box_two,signedGap,signedVolume_nat,signedVolume_nat]
  rw [he]; exact signedGap_mirror_two xs

private theorem four_good (a b c d e f : Nat) :
    Good (a+b+c+d+e+f+6) (baseTerm 4*neutralFour Q a b c d e f) := by
  have h0 := good_atom (a+b+c+d+e+f+6) 4 0 [2,4,a+1,b+1,c+1,d+1,e+1,f+1] (by decide) (by
    intro hp
    simp [intervalWidth] at hp ⊢; omega)
  have h1 := good_atom (a+b+c+d+e+f+6) 4 1 [2,2,a,(f+1)+(b+1),c+1,d+1,e+1] (by decide) (by
    intro hp
    simp [intervalWidth] at hp ⊢; omega)
  have h2 := good_atom (a+b+c+d+e+f+6) 4 1 [2,2,b,(a+1)+(c+1),d+1,e+1,f+1] (by decide) (by
    intro hp
    simp [intervalWidth] at hp ⊢; omega)
  have h3 := good_atom (a+b+c+d+e+f+6) 4 1 [2,2,c,(b+1)+(d+1),a+1,e+1,f+1] (by decide) (by
    intro hp
    simp [intervalWidth] at hp ⊢; omega)
  have h4 := good_atom (a+b+c+d+e+f+6) 4 1 [2,2,d,(c+1)+(e+1),a+1,b+1,f+1] (by decide) (by
    intro hp
    simp [intervalWidth] at hp ⊢; omega)
  have h5 := good_atom (a+b+c+d+e+f+6) 4 1 [2,2,e,(d+1)+(f+1),a+1,b+1,c+1] (by decide) (by
    intro hp
    simp [intervalWidth] at hp ⊢; omega)
  have h6 := good_atom (a+b+c+d+e+f+6) 4 1 [2,2,f,(e+1)+(a+1),b+1,c+1,d+1] (by decide) (by
    intro hp
    simp [intervalWidth] at hp ⊢; omega)
  have all := (good_add (good_add (good_add (good_add (good_add (good_add h0 h1) h2) h3) h4) h5) h6)
  convert all using 1
  unfold neutralFour neighborTerms intervalProd
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  ring

private theorem six_good (a b c d e f : Nat) :
    Good (a+b+c+d+e+f+6) (baseTerm 6*neutralSix Q a b c d e f) := by
  have h0 := good_atom (a+b+c+d+e+f+6) 6 2 [2,2,a,b,c+1,d+1,e+1,f+1] (by decide) (by
    intro hp
    simp [intervalWidth] at hp ⊢; omega)
  have h1 := good_atom (a+b+c+d+e+f+6) 6 2 [2,2,a+1,b,c,d+1,e+1,f+1] (by decide) (by
    intro hp
    simp [intervalWidth] at hp ⊢; omega)
  have h2 := good_atom (a+b+c+d+e+f+6) 6 2 [2,2,a+1,b+1,c,d,e+1,f+1] (by decide) (by
    intro hp
    simp [intervalWidth] at hp ⊢; omega)
  have h3 := good_atom (a+b+c+d+e+f+6) 6 2 [2,2,a+1,b+1,c+1,d,e,f+1] (by decide) (by
    intro hp
    simp [intervalWidth] at hp ⊢; omega)
  have h4 := good_atom (a+b+c+d+e+f+6) 6 2 [2,2,a+1,b+1,c+1,d+1,e,f] (by decide) (by
    intro hp
    simp [intervalWidth] at hp ⊢; omega)
  have h5 := good_atom (a+b+c+d+e+f+6) 6 2 [2,2,a,b+1,c+1,d+1,e+1,f] (by decide) (by
    intro hp
    simp [intervalWidth] at hp ⊢; omega)
  have all := (good_add (good_add (good_add (good_add (good_add h0 h1) h2) h3) h4) h5)
  convert all using 1
  unfold neutralSix fourTerms intervalProd
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  ring

private theorem neutral_good (a b c d e f : Nat) :
    Good (a+b+c+d+e+f+6) (traceGap (neutral true T Q a) (neutral false T Q b)
      (neutral true T Q c) (neutral false T Q d) (neutral true T Q e) (neutral false T Q f)) := by
  rw [neutral_decomposition]
  have h := good_add (good_add (two_good a b c d e f) (four_good a b c d e f)) (six_good a b c d e f)
  convert h using 1
  unfold baseTerm
  ring

/-- Wang's original fixed-weight comparison for all six independently positive
run lengths, all even ordinary linear change cutoffs and every proper radius. -/
theorem six_run_sorting (a b c d e f k dH : Nat) (hk : k%2=0)
    (hd : 2*dH < (runBits (runs a b c d e f)).length) :
    let xs := runBits (runs a b c d e f)
    WangEight.Original.volume xs.length k dH (asWord xs) ≤
      WangEight.Original.volume (sortedWord xs).length k dH (asWord (sortedWord xs)) := by
  dsimp only
  have hn : (runBits (runs a b c d e f)).length=a+b+c+d+e+f+6 := by simp [runs,runBits]; omega
  have hg := reduce_six Q T Good good_zero (fun _ _ _ => good_add)
    (fun _ h _ hp => good_shift hp h) neutral_good a b c d e f
  have h := (hg k hk).left dH (by omega)
  rw [boxZ_nat] at h
  have he : traceGap ((transfer true T Q)^(a+1)) ((transfer false T Q)^(b+1))
      ((transfer true T Q)^(c+1)) ((transfer false T Q)^(d+1))
      ((transfer true T Q)^(e+1)) ((transfer false T Q)^(f+1)) =
      (1-T^2)*(1-Q)^2*T^2*(1+Q)^2*scalarGap T Q a b c d e f := by
    simpa only [traceGap,runProduct,grouped,runs,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one,mul_assoc] using trace_all_lengths T Q a b c d e f
  rw [he,← original_volume_formula _ _ _ _ _ _ k dH hk,sub_nonneg] at h
  exact_mod_cast h

end
end WangSorting.SixRunFormal
