import WangSorting.FourGeometry
import WangSorting.FourFlips
import WangSorting.FourArithmetic
import WangSorting.Variation

namespace WangSorting.Flips

open Finset WangEight.Words
variable {n : Nat} [NeZero n]

private def masks (a : Finset (Fin n)) (r : Nat) : Finset (Finset (Fin n)) :=
  (univ.powersetCard r).filter (admitted a 4)

private def meets (a : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  univ.powersetCard 2 \ (univ \ a).powersetCard 2

private def crossPairs (a b : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (a ×ˢ b).image (fun p => {p.1,p.2})

private def leftMasks (a : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  a.image fun i => {i+1,i+1+1}

private def rightMasks (a : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  a.image fun i => {i-1,i}

omit [NeZero n] in
private theorem meets_card (a : Finset (Fin n)) :
    (meets a).card + (n-a.card).choose 2 = n.choose 2 := by
  have h : (univ \ a).powersetCard 2 ⊆ (univ : Finset (Fin n)).powersetCard 2 :=
    powersetCard_mono (subset_univ _)
  have hh := card_sdiff_add_card_eq_card h
  simpa [meets,card_powersetCard,card_sdiff_of_subset] using hh

omit [NeZero n] in
private theorem mem_meets (a : Finset (Fin n)) {i j : Fin n} (hne : i ≠ j)
    (hi : i ∈ a ∨ j ∈ a) : {i,j} ∈ meets a := by
  simp [meets,mem_powersetCard,hne]
  intro hs
  rcases hi with ha | ha
  · exact (mem_sdiff.mp (hs (by simp : i ∈ ({i,j}:Finset (Fin n))))).2 ha
  · exact (mem_sdiff.mp (hs (by simp : j ∈ ({i,j}:Finset (Fin n))))).2 ha

omit [NeZero n] in
private theorem two_in (a : Finset (Fin n)) {i j : Fin n} (hne : i ≠ j)
    (hi : i ∈ a) (hj : j ∈ a) : {i,j} ∈ a.powersetCard 2 := by
  exact mem_powersetCard.mpr ⟨by intro x hx; simp only [mem_insert,mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption, by simp [hne]⟩

omit [NeZero n] in
private theorem cross_mem (a b : Finset (Fin n)) {i j : Fin n}
    (hi : i ∈ a) (hj : j ∈ b) : {i,j} ∈ crossPairs a b := by
  exact mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩

private theorem inLeft (a : Finset (Fin n)) (i : Fin n) (hi : i-1 ∈ a) :
    {i,i+1} ∈ leftMasks a := by
  apply mem_image.mpr
  exact ⟨i-1,hi,by simp⟩

private theorem inRight (a : Finset (Fin n)) (i : Fin n) (hi : i+1 ∈ a) :
    {i,i+1} ∈ rightMasks a := by
  exact mem_image.mpr ⟨i+1,hi,by simp⟩

private theorem adjacent_score (hn : 5 ≤ n) (a : Finset (Fin n)) (i : Fin n) :
    admitted a 4 {i,i+1} ↔ a.card+2 ≤ 4+2*((if i-1 ∈ a then 1 else 0) +
      (if i+1 ∈ a then 1 else 0)) := by
  unfold admitted
  rw [boundary_adjacent_size hn,boundary_adjacent hn]
  have hd := (site_succ_ne_prev hn i).symm
  by_cases hl : i-1 ∈ a <;> by_cases hr : i+1 ∈ a <;>
    simp [hl,hr,inter_insert_of_mem,inter_insert_of_notMem,hd]

private theorem adjacent_four (hn : 5 ≤ n) (a : Finset (Fin n)) (i : Fin n)
    (hm : a.card = 4) (ht : admitted a 4 {i,i+1}) :
    {i,i+1} ∈ leftMasks a ∪ rightMasks a := by
  rw [adjacent_score hn,hm] at ht
  by_cases hl : i-1 ∈ a
  · exact mem_union_left _ (inLeft a i hl)
  by_cases hr : i+1 ∈ a
  · exact mem_union_right _ (inRight a i hr)
  simp [hl,hr] at ht

private theorem adjacent_six (hn : 5 ≤ n) (a : Finset (Fin n)) (i : Fin n)
    (hm : a.card = 6) (ht : admitted a 4 {i,i+1}) : {i,i+1} ∈ leftMasks a := by
  rw [adjacent_score hn,hm] at ht
  apply inLeft
  by_contra hh
  simp [hh] at ht
  split_ifs at ht <;> omega

private theorem adjacent_eight (hn : 5 ≤ n) (a : Finset (Fin n)) (i : Fin n)
    (hm : 8 ≤ a.card) (ht : admitted a 4 {i,i+1}) : False := by
  rw [adjacent_score hn] at ht
  split_ifs at ht <;> omega

private theorem four_pairs (hn : 5 ≤ n) (a : Finset (Fin n)) (hm : a.card=4) :
    masks a 2 ⊆ (meets (highSites a) ∪ (midSites a).powersetCard 2) ∪ (leftMasks a ∪ rightMasks a) := by
  intro mask ht
  obtain ⟨hr,hv⟩ := mem_filter.mp ht
  obtain ⟨i,j,hne,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hr).2
  by_cases h1 : i+1=j
  · subst j; exact mem_union_right _ (adjacent_four hn a i hm hv)
  by_cases h2 : j+1=i
  · subst i; rw [Finset.pair_comm] at hv ⊢
    exact mem_union_right _ (adjacent_four hn a j hm hv)
  apply mem_union_left
  rw [separate_test hn a h1 h2 hne,hm] at hv
  have hd1 := degree_le hn a i
  have hd2 := degree_le hn a j
  by_cases high : degree a i = 2 ∨ degree a j = 2
  · exact mem_union_left _ (mem_meets _ hne (by simpa [degree_high hn] using high))
  · exact mem_union_right _ (two_in _ hne ((degree_mid hn a i).mp (by omega))
      ((degree_mid hn a j).mp (by omega)))

private theorem six_pairs (hn : 5 ≤ n) (a : Finset (Fin n)) (hm : a.card=6) :
    masks a 2 ⊆ ((highSites a).powersetCard 2 ∪ crossPairs (highSites a) (midSites a)) ∪ leftMasks a := by
  intro mask ht
  obtain ⟨hr,hv⟩ := mem_filter.mp ht
  obtain ⟨i,j,hne,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hr).2
  by_cases h1 : i+1=j
  · subst j; exact mem_union_right _ (adjacent_six hn a i hm hv)
  by_cases h2 : j+1=i
  · subst i; rw [Finset.pair_comm] at hv ⊢
    exact mem_union_right _ (adjacent_six hn a j hm hv)
  apply mem_union_left
  rw [separate_test hn a h1 h2 hne,hm] at hv
  have hd1 := degree_le hn a i
  have hd2 := degree_le hn a j
  by_cases hi : degree a i = 2
  · have hI := (degree_high hn a i).mp hi
    by_cases hj : degree a j = 2
    · exact mem_union_left _ (two_in _ hne hI ((degree_high hn a j).mp hj))
    · exact mem_union_right _ (cross_mem _ _ hI ((degree_mid hn a j).mp (by omega)))
  · rw [Finset.pair_comm]
    exact mem_union_right _ (cross_mem _ _ ((degree_high hn a j).mp (by omega))
      ((degree_mid hn a i).mp (by omega)))

private theorem eight_pairs (hn : 5 ≤ n) (a : Finset (Fin n)) (hm : 8 ≤ a.card) :
    masks a 2 ⊆ (highSites a).powersetCard 2 := by
  intro mask ht
  obtain ⟨hr,hv⟩ := mem_filter.mp ht
  obtain ⟨i,j,hne,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hr).2
  by_cases h1 : i+1=j
  · subst j; exact (adjacent_eight hn a i hm hv).elim
  by_cases h2 : j+1=i
  · subst i; rw [Finset.pair_comm] at hv; exact (adjacent_eight hn a j hm hv).elim
  rw [separate_test hn a h1 h2 hne] at hv
  have hd1 := degree_le hn a i
  have hd2 := degree_le hn a j
  exact two_in _ hne ((degree_high hn a i).mp (by omega))
       ((degree_high hn a j).mp (by omega))

private theorem single_test (hn : 5 ≤ n) (a : Finset (Fin n)) (i : Fin n) :
    admitted a 4 {i} ↔ a.card+2 ≤ 4+2*degree a i := by
  simp [admitted, boundary_single hn, incident_size hn, degree]

private theorem four_singles (hn : 5 ≤ n) (a : Finset (Fin n)) (hm : a.card = 4) :
    (masks a 1).card ≤ (highSites a).card + (midSites a).card := by
  let us := highSites a ∪ midSites a
  have sub : masks a 1 ⊆ us.image (fun i => {i}) := by
    intro mask ht
    obtain ⟨hr,hv⟩ := mem_filter.mp ht
    obtain ⟨i,rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hr).2
    apply mem_image.mpr
    refine ⟨i,?_,rfl⟩
    rw [single_test hn,hm] at hv
    have hle := degree_le hn a i
    change i ∈ highSites a ∪ midSites a
    rw [mem_union,←degree_high hn,←degree_mid hn]
    omega
  exact (card_le_card sub).trans (card_image_le.trans (card_union_le ..))

private theorem six_singles (hn : 5 ≤ n) (a : Finset (Fin n)) (hm : 6 ≤ a.card) :
    (masks a 1).card ≤ (highSites a).card := by
  have sub : masks a 1 ⊆ (highSites a).image (fun i => {i}) := by
    intro mask ht
    obtain ⟨hr,hv⟩ := mem_filter.mp ht
    obtain ⟨i,rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hr).2
    rw [single_test hn] at hv
    have hle := degree_le hn a i
    exact mem_image.mpr ⟨i,(degree_high hn a i).mp (by omega),rfl⟩
  exact (card_le_card sub).trans card_image_le

private theorem eight_singles (hn : 5 ≤ n) (a : Finset (Fin n)) (hm : 8 ≤ a.card) :
    masks a 1 = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro mask ht
  obtain ⟨hr,hv⟩ := mem_filter.mp ht
  obtain ⟨i,rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hr).2
  rw [single_test hn] at hv
  have hle := degree_le hn a i
  omega

private theorem zero_mask_le (a : Finset (Fin n)) : (masks a 0).card ≤ 1 := by
  exact (card_filter_le ..).trans (by simp)

private theorem zero_mask_fixed (a : Finset (Fin n)) (h : 4 < a.card) : masks a 0 = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro mask ht
  obtain ⟨hr,hv⟩ := mem_filter.mp ht
  have hempty := card_eq_zero.mp (mem_powersetCard.mp hr).2
  subst mask
  simp [admitted,edgeBoundary] at hv
  omega


private theorem pair_bound_four (hn : 5 ≤ n) (a : Finset (Fin n)) (hm : a.card=4) :
    (masks a 2).card ≤ (meets (highSites a)).card + (midSites a).card.choose 2 + 8 := by
  have h := card_le_card (four_pairs hn a hm)
  have h1 := card_union_le (meets (highSites a) ∪ (midSites a).powersetCard 2)
    (leftMasks a ∪ rightMasks a)
  have h2 := card_union_le (meets (highSites a)) ((midSites a).powersetCard 2)
  have h3 := card_union_le (leftMasks a) (rightMasks a)
  have h4 : (leftMasks a).card ≤ a.card := card_image_le
  have h5 : (rightMasks a).card ≤ a.card := card_image_le
  rw [card_powersetCard] at h2
  omega

private theorem pair_bound_six (hn : 5 ≤ n) (a : Finset (Fin n)) (hm : a.card=6) :
    (masks a 2).card ≤ (highSites a).card.choose 2 + (highSites a).card*(midSites a).card + 6 := by
  have h := card_le_card (six_pairs hn a hm)
  have h1 := card_union_le ((highSites a).powersetCard 2 ∪ crossPairs (highSites a) (midSites a)) (leftMasks a)
  have h2 := card_union_le ((highSites a).powersetCard 2) (crossPairs (highSites a) (midSites a))
  have h3 : (leftMasks a).card ≤ a.card := card_image_le
  have h4 : (crossPairs (highSites a) (midSites a)).card ≤ (highSites a ×ˢ midSites a).card := card_image_le
  rw [card_powersetCard] at h2
  rw [card_product] at h4
  omega

private theorem pair_bound_eight (hn : 5 ≤ n) (a : Finset (Fin n)) (hm : 8 ≤ a.card) :
    (masks a 2).card ≤ (highSites a).card.choose 2 := by
  simpa [card_powersetCard] using card_le_card (eight_pairs hn a hm)


/-- A center with four or more cyclic changes has at most 6n−15 qualifying neighbors
at radius two whenever the word has at least ten positions. -/
theorem volume_radius_two_upper (hn : 10 ≤ n) (y : Word n) (hm : 4 ≤ (marks y).card) :
    WangEight.Original.volume n 4 2 y ≤ 6*n-15 := by
  by_cases large : 8 < (marks y).card
  · rw [volume_zero_of_many_marks y (by decide) (by omega)]; omega
  let a := marks y
  change 4 ≤ a.card at hm
  change ¬8 < a.card at large
  have he := marks_even y
  change a.card % 2 = 0 at he
  rw [volume_four_two]
  change (masks a 0).card + (masks a 1).card + (masks a 2).card ≤ _
  have h5 : 5 ≤ n := by omega
  have hc := site_counts a
  rcases (show a.card=4 ∨ a.card=6 ∨ a.card=8 by omega) with h4 | h6 | h8
  · have num := four_numeric n (highSites a).card (midSites a).card (meets (highSites a)).card
      hn (by omega) (by omega) (meets_card _)
    have h0 := zero_mask_le a
    have h1 := four_singles h5 a h4
    have h2 := pair_bound_four h5 a h4
    omega
  · have num := six_numeric n (highSites a).card (midSites a).card hn (by omega) (by omega)
    have h1 := six_singles h5 a (by omega)
    have h2 := pair_bound_six h5 a h6
    rw [zero_mask_fixed _ (by omega),card_empty]
    omega
  · have num := eight_numeric n (highSites a).card hn (by omega)
    have h2 := pair_bound_eight h5 a (by omega)
    rw [zero_mask_fixed _ (by omega),eight_singles h5 a (by omega),card_empty]
    omega

end WangSorting.Flips
