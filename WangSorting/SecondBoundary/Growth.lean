import WangSorting.SecondBoundary.OrdinaryGap
import WangSorting.SecondBoundary.TripleCard
import WangSorting.SecondBoundary.Combined
import WangSorting.SecondBoundary.HeightReduction
import WangSorting.SecondBoundary.WindowCounts
import WangSorting.Variation

namespace WangSorting.SecondBoundary.Growth

open Finset WangEight.Words _root_.WangSorting.SecondBoundary.TripleCharge _root_.WangSorting.SecondBoundary.Combined
open _root_.WangSorting.SecondBoundary.MarkedPrefixes _root_.WangSorting.SecondBoundary.TripleCard _root_.WangSorting.SecondBoundary.TripleSorting
open _root_.WangSorting.SecondBoundary.OrdinaryGap _root_.WangSorting.SecondBoundary.LowerClassification _root_.WangSorting.SecondBoundary.ListSplit
open _root_.WangSorting.SecondBoundary.Geometry _root_.WangSorting.SecondBoundary.WordBridge

theorem ofFn_pack {l r} (B : Marked l r) : List.ofFn (@pack l r B) = oldBits B := by
  rw [pack,List.ofFn_fin_append,List.ofFn_cons,oldBits,List.append_assoc,List.singleton_append]

theorem ofFn_packTwo {l r} (B : Marked l r) :
    List.ofFn (@packTwo l r B B.2.1) = newBits B B.2.1 := by
  rw [packTwo,List.ofFn_fin_append,List.ofFn_cons,List.ofFn_cons,newBits,List.append_assoc]
  rfl

theorem bitAt_get {l r} (B : Marked l r) (j : Fin (l+(r+2))) :
    bitAt B j.val = @packTwo l r B B.2.1 j := dif_pos j.isLt

theorem old_entry {l r} (B : Marked l r) (j : Fin (l+(r+1))) :
    bitAt B (skipSite (l+1) j.val) = @pack l r B j := by
  induction j using Fin.addCases with
  | left j =>
    have hs : skipSite (l+1) (j.castAdd (r+1)).val = (j.castAdd (r+2)).val := by
      simp [skipSite,show j.val<l+1 by omega]
    rw [hs, bitAt_get]
    simp [packTwo,pack]
  | right k =>
    cases k using Fin.cases with
    | zero =>
      have hs : skipSite (l+1) (Fin.natAdd l (0 : Fin (r+1))).val =
          (Fin.natAdd l (0 : Fin (r+2))).val := by simp [skipSite]
      rw [hs,bitAt_get]
      simp [packTwo,pack]
    | succ k =>
      have hs : skipSite (l+1) (Fin.natAdd l k.succ).val =
          (Fin.natAdd l k.succ.succ).val := by simp [skipSite]; omega
      rw [hs,bitAt_get]
      simp [packTwo,pack]

theorem new_triples {l r} (B : Marked l r) :
    (triples (bitAt B) (l+(r+2))).card = count101 (List.ofFn (@packTwo l r B B.2.1)) := by
  rw [triples_card_eq_count101]
  exact congrArg (fun f => count101 (List.ofFn f)) (funext (bitAt_get B))

theorem old_triples {l r} (B : Marked l r) :
    (away (bitAt B) (l+(r+2)) (l+1)).card = count101 (List.ofFn (@pack l r B)) := by
  rw [show l+(r+2)=l+(r+1)+1 by omega]
  rw [away_eq_deleted (bitAt B) (l+(r+1)) (l+1) (by omega), triples_card_eq_count101]
  exact congrArg (fun f => count101 (List.ofFn f)) (funext (old_entry B))

theorem doubled_bits {l r} (B : Marked l r) :
    coreWord (bitAt B) (l+(r+2)) = bits (@packTwo l r B B.2.1) := by
  funext i
  simp only [coreWord,bits,bitAt_get]

theorem rank_two_bound {a} (B : Word (a+1)) (d : ℕ)
    (many : 3 ≤ jumps B) (upper : ∀ p, jumps p ≤ 4 → hammingDist p B ≤ d+1)
    (p : Word (a+1)) (rank : jumps p = 2) : hammingDist p B ≤ d := by
  by_contra! bad
  have maximal (q : Word (a+1)) (j : WangEight.Original.jumps q ≤ 4) :
      hammingDist q B ≤ hammingDist p B := by
    rw [←WangEight.Original.jumps_eq] at j
    have := upper q j
    omega
  have im := FlipBounds.farthest_has_three_jumps B p
    (by rwa [←WangEight.Original.jumps_eq]) maximal
  rw [←WangEight.Original.jumps_eq,rank] at im
  omega

theorem zero_bound {a} (B : Word (a+1)) (d : ℕ) (many : 3 ≤ jumps B)
    (upper : ∀ p, jumps p ≤ 4 → hammingDist p B ≤ d+2)
    (p : Word (a+1)) (rank : jumps p=0) (z : p 0=0) : hammingDist p B≤d := by
  have cap := WangSorting.Flips.jumps_le_add_twice_distance B (ones (a+1))
  have flat : jumps (ones (a+1)) = 0 := by simp [jumps, ones]
  rw [← WangEight.Original.jumps_eq, ← WangEight.Original.jumps_eq, flat] at cap
  have two : 1 < (univ.filter (fun j => B j ≠ 1)).card := by
    change 1 < hammingDist B (ones (a+1))
    omega
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp two
  have b0 (k : Fin (a+1)) (mem : k ∈ univ.filter (fun j => B j ≠ 1)) : B k = 0 := by
    have := (mem_filter.mp mem).2
    omega
  exact HeightReduction.zero_margin B d i j ne (b0 _ hi) (b0 _ hj) upper p rank z

private theorem weight_dist {a} (B : Fin a → Bool) :
    hammingDist (fun _ => (0 : Fin 2)) (bits B) = (List.ofFn B).count true := by
  unfold hammingDist
  rw [card_filter]
  unfold bits
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Fin.sum_univ_succ,List.ofFn_succ]
    have tail := ih (fun i => B i.succ)
    cases B 0 <;> simpa [Nat.add_comm] using tail

private theorem weight_bounds {a} (B : Fin (a+1) → Bool) (d : ℕ)
    (one : B 0=true) (zero : ∀ p : Word (a+1), jumps p=0 → p 0=0 → hammingDist p (bits B)≤d) :
    0 < (List.ofFn B).count true ∧ (List.ofFn B).count true ≤ d := by
  refine ⟨?_,?_⟩
  · rw [List.ofFn_succ,one]
    simp
  · rw [← weight_dist]
    exact zero _ (by simp [jumps]) rfl

theorem collected_gap {a} (B : Fin (a+1) → Bool) (b d : ℕ)
    (one : B 0=true) (proper : 2*d < a+1+(b+1))
    (low : ∀ p : Word (a+1), jumps p≤3 → hammingDist p (bits B) ≤ d+1)
    (zero : ∀ p : Word (a+1), jumps p=0 → p 0=0 → hammingDist p (bits B)≤d) :
    let n := a+1+(b+1)
    LongRun.gap (List.ofFn B ++ List.replicate (b+1) false) 4 d =
      4*((n-2*d-1:ℕ):ℤ)*count101 (List.ofFn B) + (literal B n d 4).card -
      (b+1:ℕ)*(∑ h ∈ heights n d, boundaryCount (bits B) 2 h : ℕ) := by
  obtain ⟨pos,short⟩ := weight_bounds B d one zero
  have slab := core_gap B b d pos short proper low zero
  dsimp only at slab ⊢
  rw [sum_sub_distrib,←mul_sum] at slab
  rw [← Nat.cast_sum, WindowCounts.four_change_slab,← Nat.cast_sum] at slab
  linarith

set_option maxHeartbeats 3000000 in
/-- Nonnegative gain, with a quantitative surplus, for actual ordinary balls before
and after duplication. The height caps constrain only original Hamming distances
of candidate words. Both split endpoints and every mark position are allowed. -/
theorem singleton_gain {l r} (B : Marked l r) (b m d : ℕ)
    (len : l+(r+1)+(b+1)=2*d+1+m) (height : d+1≤l+(r+1))
    (oldOne : @pack l r B 0=true) (newOne : @packTwo l r B B.2.1 0=true)
    (newEnd : @packTwo l r B B.2.1 (Fin.last (l+r+1))=true)
    (oldMany : 3≤jumps (bits (@pack l r B))) (newMany : 3≤jumps (bits (@packTwo l r B B.2.1)))
    (oldHeight : ∀ p, jumps p≤4 → hammingDist p (bits (@pack l r B)) ≤ d+1)
    (newHeight : ∀ p, jumps p≤4 → hammingDist p (bits (@packTwo l r B B.2.1)) ≤ d+2) :
    oldGap B (b+1) d + 3*(m:ℤ)*(through (bitAt B) (l+(r+2)) (l+1)).card +
      (triples (bitAt B) (l+(r+2))).card ≤ newGap B (b+1) d := by
  let n := l+(r+1)+(b+1)
  have rel : l+(r+2)+(b+1) = n+1 := by dsimp [n]; omega
  have prop : 2*d<n := by dsimp [n]; omega
  have oldZero := zero_bound (a:=l+r) (bits (@pack l r B)) d oldMany
    (fun p hp => (oldHeight p hp).trans (Nat.le_succ (d+1)))
  have old := collected_gap (a:=l+r) (@pack l r B) b d oldOne prop
    (fun p hp => oldHeight p (by omega)) oldZero
  have oldFee := WindowCounts.two_change_inactive (a:=l+r)
    (bits (@pack l r B)) n d (rank_two_bound (a:=l+r) (bits (@pack l r B)) d oldMany oldHeight)
  have newEnds : bits (@packTwo l r B B.2.1) (Fin.last (l+r+1)) = bits (@packTwo l r B B.2.1) 0 := by
    simp [bits,newEnd,newOne]
  have new := collected_gap (a:=l+r+1) (@packTwo l r B B.2.1) b d newOne
    (by dsimp [n] at prop; omega)
    (HeightReduction.low_rank_margin (a:=l+r+1) (bits (@packTwo l r B B.2.1)) d newEnds newMany newHeight)
    (zero_bound (a:=l+r+1) (bits (@packTwo l r B B.2.1)) d newMany newHeight)
  have middle : d+1 ∈ heights (n+1) d := mem_Ioo.mpr ⟨by omega,by omega⟩
  have newFee := WindowCounts.two_change_slab (a:=l+r+1)
    (bits (@packTwo l r B B.2.1)) (n+1) d (rank_two_bound (a:=l+r+1) (bits (@packTwo l r B B.2.1)) (d+1) newMany newHeight) middle
  have geom := WindowCounts.two_change_canonical (bitAt B) (l+r+1) d
  have geom' : boundaryCount (a:=l+r+1) (bits (@packTwo l r B B.2.1)) 2 (d+1) =
      (canonical (bitAt B) (l+(r+2)) d).card := by
    rw [← doubled_bits]
    exact geom
  apply literal_sign_from_slab_identities B (b+1) m d len height
  · rw [doubled_bits,← WangEight.Original.jumps_eq]
    exact newMany
  · rw [doubled_bits]
    intro z hz
    exact newHeight z (by rwa [← WangEight.Original.jumps_eq] at hz)
  · dsimp only at old
    change LongRun.gap (List.ofFn (@pack l r B) ++ List.replicate (b+1) false) 4 d =
      4*((n-2*d-1:ℕ):ℤ)*count101 (List.ofFn (@pack l r B)) + (literal (@pack l r B) n d 4).card -
      (b+1:ℕ)*(∑ h ∈ heights n d, boundaryCount (a:=l+r) (bits (@pack l r B)) 2 h : ℕ) at old
    rw [oldFee,show n-2*d-1 = m by dsimp [n]; omega] at old
    change LongRun.gap (oldBits B ++ _) 4 d = _
    rw [old_triples,←ofFn_pack]
    simpa only [Nat.cast_zero,mul_zero,sub_zero] using old
  · dsimp only at new
    change LongRun.gap (List.ofFn (@packTwo l r B B.2.1) ++ List.replicate (b+1) false) 4 d =
      4*((l+(r+2)+(b+1)-2*d-1:ℕ):ℤ)*count101 (List.ofFn (@packTwo l r B B.2.1)) +
      (literal (@packTwo l r B B.2.1) (l+(r+2)+(b+1)) d 4).card -
      (b+1:ℕ)*(∑ h ∈ heights (l+(r+2)+(b+1)) d,
        boundaryCount (a:=l+r+1) (bits (@packTwo l r B B.2.1)) 2 h : ℕ) at new
    rw [rel,newFee,geom',show n+1-2*d-1 = m+1 by dsimp [n]; omega] at new
    change LongRun.gap (newBits B B.2.1 ++ _) 4 d = _
    rw [new_triples,←ofFn_packTwo]
    simpa only [Nat.cast_add,Nat.cast_one] using new

end WangSorting.SecondBoundary.Growth
