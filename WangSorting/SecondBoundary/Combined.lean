import WangSorting.SecondBoundary.SignBound
import WangSorting.SecondBoundary.TripleCharge
import WangSorting.SecondBoundary.MarkedPrefixes
import WangSorting.SecondBoundary.Geometry

namespace WangSorting.SecondBoundary.Combined

open _root_.WangSorting.SecondBoundary.MarkedPrefixes _root_.WangSorting.SecondBoundary.TripleCharge

def bitAt {l r} (B : Marked l r) (i : ℕ) : Bool :=
  if h : i < l+(r+2) then packTwo B B.2.1 ⟨i,h⟩ else false

abbrev oldGap {l r} (B : Marked l r) (M d : ℕ) : ℤ :=
  LongRun.gap (oldBits B ++ List.replicate M false) 4 d

abbrev newGap {l r} (B : Marked l r) (M d : ℕ) : ℤ :=
  LongRun.gap (newBits B B.2.1 ++ List.replicate M false) 4 d

/-- Conditional bridge to the original volumes. The explicit inputs are the
window geometry, its one-error-layer description, and the two shell identities.
All triple and saturated-prefix inequalities are discharged by the kernel. -/
theorem sign_from_slab_identities {l r} (B : Marked l r) (M m d : ℕ)
    (A : Finset Ends) (len : l+(r+1)+M=2*d+1+m) (height : d+1 ≤ l+(r+1))
    (aligned : ∀ e ∈ A, Aligned (bitAt B) (l+(r+2)) e)
    (uniform : ∀ e ∈ A, (errors (bitAt B) (l+(r+2)) e).card=d+1)
    (marked : ∀ e ∈ A, l+1 ∈ errors (bitAt B) (l+(r+2)) e)
    (oldSlab : oldGap B M d = 4*(m:ℤ)*(away (bitAt B) (l+(r+2)) (l+1)).card +
      (literal (pack B) (l+(r+1)+M) d 4).card)
    (newSlab : newGap B M d = 4*((m:ℤ)+1)*(triples (bitAt B) (l+(r+2))).card +
      (literal (packTwo B B.2.1) (l+(r+1)+M+1) d 4).card-(M:ℤ)*A.card) :
    oldGap B M d + 3*(m:ℤ)*(through (bitAt B) (l+(r+2)) (l+1)).card +
      (triples (bitAt B) (l+(r+2))).card ≤ newGap B M d := by
  obtain ⟨charge,mark,split⟩ := uniform_second_charge (bitAt B) (l+(r+2)) d (l+1)
    A aligned uniform marked
  exact SignBound.growth_of_two_boundaries _ _ _ _ _ _ _ _ _ _ _ _ len height
    mark charge split (saturated_literal_mono B _ d 4) oldSlab newSlab

private theorem inserted_pair_eq {l r} (B : Marked l r) : bitAt B l = bitAt B (l+1) := by
  have h₀ : l < l+(r+2) := by omega
  have h₁ : l+1 < l+(r+2) := by omega
  simp only [bitAt,dif_pos h₀,dif_pos h₁]
  have at₀ : (⟨l,h₀⟩ : Fin (l+(r+2))) = Fin.natAdd l (0 : Fin (r+2)) := Fin.ext (by simp)
  have at₁ : (⟨l+1,h₁⟩ : Fin (l+(r+2))) = Fin.natAdd l (Fin.succ (0 : Fin (r+1))) :=
    Fin.ext (by simp)
  rw [at₀,at₁]
  simp [packTwo]

/-- The word-count sign given the two shell identities. Literal height and
changes now suffice to derive the geometry of every contributing interval. -/
theorem literal_sign_from_slab_identities {l r} (B : Marked l r) (M m d : ℕ)
    (len : l+(r+1)+M=2*d+1+m) (height : d+1 ≤ l+(r+1))
    (many : 3 ≤ WangEight.Original.jumps (Geometry.coreWord (bitAt B) (l+(r+2))))
    (upper : ∀ z, WangEight.Original.jumps z ≤ 4 →
      hammingDist z (Geometry.coreWord (bitAt B) (l+(r+2))) ≤ d+2)
    (oldSlab : oldGap B M d = 4*(m:ℤ)*(away (bitAt B) (l+(r+2)) (l+1)).card +
      (literal (pack B) (l+(r+1)+M) d 4).card)
    (newSlab : newGap B M d = 4*((m:ℤ)+1)*(triples (bitAt B) (l+(r+2))).card +
      (literal (packTwo B B.2.1) (l+(r+1)+M+1) d 4).card -
      (M:ℤ)*(Geometry.canonical (bitAt B) (l+(r+2)) d).card) :
    oldGap B M d + 3*(m:ℤ)*(through (bitAt B) (l+(r+2)) (l+1)).card +
      (triples (bitAt B) (l+(r+2))).card ≤ newGap B M d := by
  obtain ⟨aligned,uniform,marked⟩ := Geometry.literal_geometry (bitAt B) (l+(r+2))
    d l (by omega) (inserted_pair_eq B) many upper
  exact sign_from_slab_identities B M m d _ len height aligned uniform marked oldSlab newSlab

end WangSorting.SecondBoundary.Combined
