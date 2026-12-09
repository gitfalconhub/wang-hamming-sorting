import WangSorting.AlternatingSign
import WangSorting.RunReduction

namespace WangSorting.Alternating

open WangSorting.RunProfiles WangSorting.TraceBridge WangSorting.LongRun WangSorting.SixRunFormal
open WangSorting.RunDifferences WangEight.Words

private def bits (n : Nat) := word true (List.replicate (2*n) 1)

private theorem bits_succ (n : Nat) : bits (n+1)=true::false::bits n := by
  unfold bits
  rw [show 2*(n+1)=2*n+1+1 by omega,List.replicate_succ,List.replicate_succ]
  rfl

private theorem counts (n : Nat) : (bits n).count true=n ∧ (bits n).count false=n := by
  induction n with
  | zero => decide +kernel
  | succ n ih => simp [bits_succ,ih]

private theorem prod_bits (n : Nat) :
    ((bits n).map (fun b=>transfer b T Q)).prod = pair T Q ^ n := by
  induction n with
  | zero => simp [bits,word]
  | succ n ih =>
    rw [bits_succ,pow_succ']
    simp only [List.map_cons,List.prod_cons,ih,pair,tm,fm,mul_assoc]

private theorem source_value (xs : List Bool) (hn : 0<xs.length) (d : Nat) :
    box 4 d (polynomial (asWord xs)) = value xs 4 d := by
  suffices h : ∀ {n}, 0<n → ∀ y : Word n,
      box 4 d (polynomial y) = (WangEight.Original.volume n 4 d y : ℤ) from h hn _
  intro n hn y
  cases n with
  | zero => omega
  | succ n => exact even_volume_from_trace y _ _ (by decide)

/-- All proper radii of every positive even alternating center, in exactly
the original linear-jump volume used by Wang's conjecture. -/
theorem alternating_profile (h d : Nat) (hd : d<h) :
    0 ≤ gap (word true (List.replicate (2*h) 1)) 4 d := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h≠0)
  let xs := bits (n+1)
  have ct := counts (n+1)
  have hs : sortedWord xs=List.replicate (n+1) true ++ List.replicate (n+1) false := by
    simp only [sortedWord,xs,ct]
  have len : 0<xs.length := by simp [xs,bits_succ]
  have lens : 0<(sortedWord xs).length := by simp [hs]
  have st : polynomial (asWord (sortedWord xs)) = sortedTrace T Q (n+1) := by
    rw [hs,polynomial,product_asWord]
    simp [sortedTrace,tm,fm]
  have atc : polynomial (asWord xs) = altTrace T Q (n+1) := by
    rw [polynomial,product_asWord]
    exact congrArg Matrix.trace (prod_bits _)
  change 0 ≤ gap xs 4 d
  rw [gap,←source_value _ lens,←source_value _ len,st,atc,←map_sub]
  exact diff_nonnegative n d hd

/-- The original cutoff-four comparison for every even all-unit profile. -/
theorem cutoff_four_alternating_profile (m d : Nat) (hp : 2*d<m) (he : m%2=0) :
    0 ≤ gap (word true (List.replicate m 1)) 4 d := by
  have eq : m=2*(m/2) := by omega
  rw [eq]
  exact alternating_profile (m/2) d (by omega)

/-- The two alternating base cases singled out by the sharp core reduction. -/
theorem alternating_bases (m d : Nat) (hm : m=2*d+2 ∨ m=2*d+4) :
    0 ≤ gap (word true (List.replicate m 1)) 4 d := by
  rcases hm with rfl|rfl
  · simpa only [show 2*d+2=2*(d+1) by omega] using alternating_profile (d+1) d (by omega)
  · simpa only [show 2*d+4=2*(d+2) by omega] using alternating_profile (d+2) d (by omega)

end WangSorting.Alternating
