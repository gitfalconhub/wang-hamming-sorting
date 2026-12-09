import WangSorting.Theorem
import WangSorting.FourFlips

namespace WangSorting.Flips

open Finset WangEight.Words

private def linearMarks {n} (x : Word n) : Finset (Fin n) :=
  univ.filter fun i => ∃ j : Fin n, j.val = i.val + 1 ∧ x i ≠ x j

/-- Each flipped vertex is incident to at most two linear change edges. -/
theorem jumps_flip_le {n : Nat} [NeZero n] (y : Word n) (s : Finset (Fin n)) :
    WangEight.Original.jumps (flip y s) ≤ WangEight.Original.jumps y + 2 * s.card := by
  have he : linearMarks (flip y s) ⊆ linearMarks y ∪ s ∪ (s.image (· - 1)) := by
    intro i hi
    obtain ⟨_,j,hj,hd⟩ := mem_filter.mp hi
    by_cases h : y i ≠ y j
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,j,hj,h⟩))
    by_cases hs : i ∈ s
    · exact mem_union_left _ (mem_union_right _ hs)
    have hjm : j ∈ s := by by_contra hh; exact h (by simpa [flip,hs,hh] using hd)
    have heq : i+1=j := by
      apply Fin.ext
      have bound := j.isLt
      rw [Fin.val_add_one_of_lt' (by omega : i.val+1<n)]; omega
    exact mem_union_right _ (mem_image.mpr ⟨j,hjm,by rw [← heq]; simp⟩)
  have hc := card_le_card he
  have h1 := card_union_le (linearMarks y ∪ s) (s.image (·-1))
  have h2 := card_union_le (linearMarks y) s
  have h3 : (s.image (·-1)).card ≤ s.card := card_image_le
  change (linearMarks (flip y s)).card ≤ (linearMarks y).card + 2 * s.card
  omega

/-- In fact the linear jump count is 2-Lipschitz in Hamming distance. -/
theorem jumps_le_add_twice_distance {n : Nat} (x y : Word n) :
    WangEight.Original.jumps x ≤ WangEight.Original.jumps y + 2 * hammingDist x y := by
  cases n with
  | zero => simp [WangEight.Original.jumps]
  | succ n =>
    let s := errorsEquiv y x
    have h := jumps_flip_le y s
    have he : flip y s = x := (errorsEquiv y).left_inv x
    rwa [he] at h

theorem sorted_jumps_le_one {n : Nat} (y : Word n) :
    WangEight.Original.jumps (sortedCenter y) ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  have key {i : Fin n} (hi : i ∈ linearMarks (sortedCenter y)) : i.val+1 = weight y := by
    obtain ⟨_,v,hv,ne⟩ := mem_filter.mp hi
    unfold sortedCenter at ne
    split_ifs at ne <;> omega
  exact Fin.ext (by have := key hi; have := key hj; omega)

private theorem volume_masks {n : Nat} (y : Word n) (k d : Nat) :
    WangEight.Original.volume n k d y =
      (univ.filter fun s : Finset (Fin n) => WangEight.Original.jumps (flip y s) ≤ k ∧ s.card ≤ d).card := by
  unfold WangEight.Original.volume
  apply card_equiv (errorsEquiv y)
  intro x
  have he : flip y (errorsEquiv y x) = x := (errorsEquiv y).left_inv x
  simp only [mem_filter,mem_univ,true_and,he]; rfl

/-- If the cutoff is at least twice the radius plus one, sorting gives a full ball.
    The bound works with either parity of the linear cutoff. -/
theorem sorted_volume_large_cutoff {n k d : Nat} (hk : 2*d+1 ≤ k) (y : Word n) :
    WangEight.Original.volume n k d y ≤ WangEight.Original.volume n k d (sortedCenter y) := by
  rw [volume_masks,volume_masks]
  apply card_le_card
  intro s hs
  obtain ⟨_, h, hsize⟩ := mem_filter.mp hs
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_,hsize⟩
  have h1 := sorted_jumps_le_one y
  have hh := jumps_le_add_twice_distance (flip (sortedCenter y) s) (sortedCenter y)
  rw [hamming_flip] at hh
  omega

/-- A center farther than the maximum possible variation correction has zero volume. -/
theorem volume_zero_of_many_changes {n k d : Nat} (y : Word n)
    (h : k + 2*d < WangEight.Original.jumps y) : WangEight.Original.volume n k d y = 0 := by
  rw [WangEight.Original.volume,card_eq_zero,filter_eq_empty_iff]
  intro x _
  have hh := jumps_le_add_twice_distance y x
  rw [hammingDist_comm] at hh
  omega

theorem edgeBoundary_card_le {n : Nat} [NeZero n] (s : Finset (Fin n)) :
    (edgeBoundary s).card ≤ 2*s.card := by
  have subset : edgeBoundary s ⊆ s ∪ s.image (· - 1) := by
    intro i hi
    obtain ⟨_,hx⟩ := mem_filter.mp hi
    by_cases hs : i ∈ s
    · exact mem_union_left _ hs
    have hj : i+1 ∈ s := by tauto
    exact mem_union_right _ (mem_image.mpr ⟨i+1,hj,by simp⟩)
  have ha := card_le_card subset
  have hu := card_union_le s (s.image (·-1))
  have hi : (s.image (·-1)).card ≤ s.card := card_image_le
  omega

/-- A high cyclic change count rules out every word in the Hamming ball. -/
theorem volume_zero_of_many_marks {n k d : Nat} [NeZero n] (y : Word n) (hk : k%2=0)
    (hm : k + 2*d < (marks y).card) : WangEight.Original.volume n k d y = 0 := by
  rw [volume_even y k d hk,card_eq_zero,filter_eq_empty_iff]
  intro s _ h
  have he := edgeBoundary_card_le s
  have ht : (marks y ∩ edgeBoundary s).card ≤ (edgeBoundary s).card := card_le_card inter_subset_right
  obtain ⟨hs,ha⟩ := h
  unfold admitted at ha
  omega

/-- At the largest proper radius in odd length, complementary candidates partition the
    admissible family into pairs, exactly one member of each pair being close. -/
theorem odd_midpoint_double_volume {n d : Nat} (hn : n=2*d+1) (k : Nat) (y : Word n) :
    2 * WangEight.Original.volume n k d y =
      (univ.filter fun x : Word n => WangEight.Original.jumps x ≤ k).card := by
  let F := univ.filter fun x : Word n => WangEight.Original.jumps x ≤ k
  have total := card_filter_add_card_filter_not (s:=F) (fun x => hammingDist x y ≤ d)
  have split : (F.filter (fun x => hammingDist x y ≤ d)).card =
      (F.filter (fun x => ¬ hammingDist x y ≤ d)).card := by
    apply card_equiv (mapBits_involutive (n:=n) (fun _ => true)).toPerm
    intro x
    change x ∈ F.filter _ ↔ opposite x ∈ F.filter _
    simp only [F,mem_filter,mem_univ,true_and,← WangEight.Original.jumps_eq,opposite_jumps]
    have h := opposite_dist x y
    omega
  have near : (F.filter (fun x => hammingDist x y ≤ d)).card = WangEight.Original.volume n k d y := by
    simp [F,WangEight.Original.volume,filter_filter]
  change (F.filter (fun x => hammingDist x y ≤ d)).card +
    (F.filter (fun x => ¬ hammingDist x y ≤ d)).card = F.card at total
  rw [← split,near] at total
  change _ = F.card
  omega

theorem odd_midpoint_equal {n d : Nat} (hn : n=2*d+1) (k : Nat) (y z : Word n) :
    WangEight.Original.volume n k d y = WangEight.Original.volume n k d z := by
  have := odd_midpoint_double_volume hn k y
  have := odd_midpoint_double_volume hn k z
  omega

end WangSorting.Flips
