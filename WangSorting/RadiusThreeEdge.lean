import WangSorting.Variation
import WangSorting.FourSortedLower

namespace WangSorting.Flips

open Finset WangEight.Words

/-- At the largest cyclic change count for which any word can still enter the ball,
every successful mask must use the full radius and all its incident edges must change. -/
theorem extremal_mask {n k d : Nat} [NeZero n] (a s : Finset (Fin n))
    (ha : a.card = k+2*d) (hs : s.card ≤ d) (hp : admitted a k s) :
    s.card=d ∧ (edgeBoundary s).card=2*d ∧ edgeBoundary s ⊆ a ∧ s ⊆ a := by
  have hb := edgeBoundary_card_le s
  have hi : (a ∩ edgeBoundary s).card ≤ (edgeBoundary s).card := card_le_card inter_subset_right
  unfold admitted at hp
  have h1 : s.card=d := by omega
  have h2 : (edgeBoundary s).card=2*d := by omega
  have h3 : a ∩ edgeBoundary s = edgeBoundary s :=
    eq_of_subset_of_card_le inter_subset_right (by omega)
  have h4 : edgeBoundary s ⊆ a := by rw [← h3]; exact inter_subset_left
  let cover := s ∪ s.image (· - 1)
  have hsub : edgeBoundary s ⊆ cover := by
    intro i hi
    obtain ⟨_,hx⟩ := mem_filter.mp hi
    by_cases hs : i ∈ s
    · exact mem_union_left _ hs
    have hj : i+1 ∈ s := by tauto
    exact mem_union_right _ (mem_image.mpr ⟨i+1,hj,by simp⟩)
  have hu := card_union_le s (s.image (·-1))
  have hii : (s.image (·-1)).card ≤ s.card := card_image_le
  have he : edgeBoundary s=cover := eq_of_subset_of_card_le hsub (by change (s ∪ _).card ≤ _; omega)
  exact ⟨h1,h2,h4,(show s ⊆ cover from subset_union_left).trans (he ▸ h4)⟩

/-- A length-independent bound for every even cutoff at the maximum surviving
change count. At cutoff four and radius three this specializes to 120. -/
theorem volume_extremal_bound {n k d : Nat} [NeZero n] (y : Word n) (hk : k%2=0)
    (hm : (marks y).card=k+2*d) :
    WangEight.Original.volume n k d y ≤ (k+2*d).choose d := by
  rw [volume_even y k d hk]
  calc
    _ ≤ ((marks y).powersetCard d).card := by
      apply card_le_card
      intro s hs
      obtain ⟨_,h,hh⟩ := mem_filter.mp hs
      obtain ⟨hc,_,_,ha⟩ := extremal_mask (marks y) s hm h hh
      exact mem_powersetCard.mpr ⟨ha,hc⟩
    _ = _ := by rw [card_powersetCard,hm]

/-- Ten or more cyclic changes at length at least 23 give Wang's radius-three comparison. -/
theorem radius_three_many_changes {n : Nat} [NeZero n] (hn : 23 ≤ n) (y : Word n)
    (hm : 10 ≤ (marks y).card) :
    WangEight.Original.volume n 4 3 y ≤ WangEight.Original.volume n 4 3 (sortedCenter y) := by
  by_cases he : (marks y).card=10
  · have upper := volume_extremal_bound (k:=4) (d:=3) y (by decide) (by omega)
    have lower := SortedLower.sorted_volume_lower_of_marks (by omega : 5≤n) y (by omega)
    have mono : WangEight.Original.volume n 4 2 (sortedCenter y) ≤
        WangEight.Original.volume n 4 3 (sortedCenter y) := by
      apply card_le_card
      intro x hx
      obtain ⟨_,hh,hd⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_univ _,hh,by omega⟩
    norm_num [Nat.choose] at upper
    omega
  · rw [volume_zero_of_many_marks y (by decide : 4%2=0) (by omega : 4+2*3 < (marks y).card)]
    exact Nat.zero_le _

end WangSorting.Flips
