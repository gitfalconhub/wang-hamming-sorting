import WangSorting.SecondBoundary.FlipBounds
import WangSorting.SecondBoundary.Rigidity

namespace WangSorting.SecondBoundary.Alignment

open WangEight.Original _root_.WangSorting.SecondBoundary.FlipBounds _root_.WangSorting.SecondBoundary.Rigidity

/-- The literal candidate with ones on [a,b) and zeros elsewhere. -/
def window (n a b : ℕ) (i : Fin n) : Fin 2 := if a ≤ i.val ∧ i.val < b then 1 else 0

theorem window_two (n a b : ℕ) : jumps (window n a b) ≤ 2 := by
  have h := flipWindow_cost (fun _ : Fin n => (0 : Fin 2)) a b
  have e : flipWindow (fun _ : Fin n => (0 : Fin 2)) a b = window n a b := by
    funext i; simp only [flipWindow,window,sub_zero]
  simpa [e, jumps] using h

/-- An improvement among candidates with ≤2 changes would attain the global
cutoff-four maximum, which cannot have two spare changes. -/
theorem best_at_two {n : ℕ} (B x : Fin n → Fin 2) (many : 3 ≤ jumps B)
    (near : ∀ z : Fin n → Fin 2, jumps z ≤ 4 → hammingDist z B ≤ hammingDist x B+1)
    (y : Fin n → Fin 2) (low : jumps y ≤ 2) : hammingDist y B ≤ hammingDist x B := by
  by_contra! improve
  have top := farthest_has_three_jumps B y many (fun z hz => (near z hz).trans improve)
  omega

/-- Moving one endpoint of a window by one site only toggles that site. -/
private theorem move_one {n a b c e : ℕ} (i : Fin n)
    (changes : ∀ j : Fin n, (c ≤ j.val ∧ j.val < e) ↔
        ((a ≤ j.val ∧ j.val < b) ↔ j.val ≠ i.val)) :
    flipAt (window n a b) i = window n c e := by
  funext j
  have h := changes j
  by_cases eq : j=i
  · subst j
    simp only [flipAt,window,if_true]
    split_ifs <;> first | decide | exfalso; omega
  · have ne : j.val ≠ i.val := fun he => eq (Fin.ext he)
    have same : (c ≤ j.val ∧ j.val < e) ↔ (a ≤ j.val ∧ j.val < b) := by simpa [ne] using h
    simp only [flipAt,eq,if_false,window,same]

private theorem different_at_flank {n a b c e : ℕ} (B : Fin n → Fin 2) (i : Fin n)
    (many : 3 ≤ jumps B) (near : ∀ z : Fin n → Fin 2, jumps z ≤ 4 →
      hammingDist z B ≤ hammingDist (window n a b) B+1)
    (changes : ∀ j : Fin n, (c ≤ j.val ∧ j.val < e) ↔
        ((a ≤ j.val ∧ j.val < b) ↔ j.val ≠ i.val)) : window n a b i ≠ B i := by
  intro agreement
  have eq := move_one i changes
  have gain := distance_flipAt_agree (window n a b) B i agreement
  rw [eq] at gain
  have bound := best_at_two B (window n a b) many near (window n c e) (window_two n c e)
  omega

/-- At a one-below-maximal two-change candidate all four literal core bits
on the left and the right sides of its two cuts are 1,0 and 0,1. -/
theorem aligned_flanks {n a b : ℕ} (B : Fin n → Fin 2)
    (ha : 0 < a) (hab : a < b) (hb : b < n) (many : 3 ≤ jumps B)
    (near : ∀ z : Fin n → Fin 2, jumps z ≤ 4 →
      hammingDist z B ≤ hammingDist (window n a b) B+1) :
    B ⟨a-1,by omega⟩=1 ∧ B ⟨a,by omega⟩=0 ∧ B ⟨b-1,by omega⟩=0 ∧ B ⟨b,hb⟩=1 := by
  have leftOutside := different_at_flank (c:=a-1) (e:=b) B ⟨a-1,by omega⟩ many near
    (fun j => by dsimp only; omega)
  have leftInside := different_at_flank (c:=a+1) (e:=b) B ⟨a,by omega⟩ many near
    (fun j => by dsimp only; omega)
  have rightInside := different_at_flank (c:=a) (e:=b-1) B ⟨b-1,by omega⟩ many near
    (fun j => by dsimp only; omega)
  have rightOutside := different_at_flank (c:=a) (e:=b+1) B ⟨b,hb⟩ many near
    (fun j => by dsimp only; omega)
  have bit {v : Fin 2} : (0 ≠ v → v=1) ∧ (1 ≠ v → v=0) := by fin_cases v <;> decide
  refine ⟨bit.1 ?_,bit.2 ?_,bit.2 ?_,bit.1 ?_⟩
  · simpa [window,show ¬a ≤ a-1 by omega] using leftOutside
  · simpa [window,hab] using leftInside
  · simpa [window,show a ≤ b-1 by omega,show b-1 < b by omega] using rightInside
  · simpa [window] using rightOutside

/-- An adjacent pair of equal core bits cannot straddle an aligned cut. Its
two candidate bits must therefore both be opposite to the core bits. -/
theorem equal_neighbors_disagree {n a b : ℕ} (B : Fin n → Fin 2)
    (ha : 0 < a) (hab : a < b) (hb : b < n) (many : 3 ≤ jumps B)
    (near : ∀ z : Fin n → Fin 2, jumps z ≤ 4 →
      hammingDist z B ≤ hammingDist (window n a b) B+1)
    (i j : Fin n) (next : j.val=i.val+1) (equal : B i=B j) :
    window n a b i ≠ B i ∧ window n a b j ≠ B j := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := aligned_flanks B ha hab hb many near
  have diff_a : j.val ≠ a := by
    intro hit
    have hleft : i = ⟨a-1,by omega⟩ := Fin.ext (by dsimp; omega)
    have hright : j = ⟨a,by omega⟩ := Fin.ext hit
    have mismatch : (1 : Fin 2) = 0 :=
      ((congrArg B hleft).trans h₁).symm.trans (equal.trans ((congrArg B hright).trans h₂))
    contradiction
  have diff_b : j.val ≠ b := by
    intro hit
    have hleft : i = ⟨b-1,by omega⟩ := Fin.ext (by dsimp; omega)
    have hright : j = ⟨b,hb⟩ := Fin.ext hit
    have mismatch : (0 : Fin 2) = 1 :=
      ((congrArg B hleft).trans h₃).symm.trans (equal.trans ((congrArg B hright).trans h₄))
    contradiction
  have same : window n a b i = window n a b j := by
    have h : (a ≤ i.val ∧ i.val < b) ↔ a ≤ j.val ∧ j.val < b := by omega
    simp only [window,h]
  have no := no_adjacent_agreements B _ (window_two n a b) near i j next
  rw [same,equal] at no ⊢
  tauto

end WangSorting.SecondBoundary.Alignment
