import WangSorting.SecondBoundary.TripleCharge
import WangSorting.SecondBoundary.TripleSorting

namespace WangSorting.SecondBoundary.TripleCard

open Finset _root_.WangSorting.SecondBoundary.TripleCharge _root_.WangSorting.SecondBoundary.TripleSorting

private abbrev shifted (B : ℕ → Bool) := fun i => B (i+1)
private abbrev word (B : ℕ → Bool) (L : ℕ) :=
  List.ofFn (fun i : Fin L => B i.val)

private def ones (B : ℕ → Bool) (L : ℕ) : ℕ :=
  ∑ i ∈ range L, if B i=true then 1 else 0

private def pairs (B : ℕ → Bool) (L : ℕ) : ℕ :=
  ∑ i ∈ range L, ∑ j ∈ range L, if i<j ∧ B i=false ∧ B j=true then 1 else 0

private theorem word_succ (B : ℕ → Bool) (L : ℕ) :
    word B (L+1) = B 0 :: word (shifted B) L := List.ofFn_succ

private theorem ones_eq (B : ℕ → Bool) (L : ℕ) :
    ones B L = (word B L).count true := by
  induction L generalizing B with
  | zero => simp [ones,word]
  | succ L ih =>
    rw [word_succ,ones,sum_range_succ']
    change ones (shifted B) L + _ = _
    rw [ih]
    cases z : B 0 <;> simp

private theorem pairs_succ (B : ℕ → Bool) (L : ℕ) :
    pairs B (L+1) = pairs (shifted B) L + if B 0 then 0 else ones (shifted B) L := by
  simp only [pairs,ones,shifted,sum_range_succ']
  cases B 0 <;> simp

private theorem pairs_eq (B : ℕ → Bool) (L : ℕ) :
    pairs B L = count01 (word B L) := by
  induction L generalizing B with
  | zero => simp [pairs,word,count01]
  | succ L ih =>
    rw [pairs_succ,word_succ,ih,ones_eq]
    cases z : B 0 <;> simp [count01]

private theorem triples_succ (B : ℕ → Bool) (L : ℕ) :
    (triples B (L+1)).card = (triples (shifted B) L).card +
      if B 0 then pairs (shifted B) L else 0 := by
  simp only [triples,card_filter,sum_product,shifted,pairs,sum_range_succ']
  by_cases z : B 0 = true <;> simp [z]

/-- The finite set of literal 101 triples is counted by the left-to-right list recurrence. -/
theorem triples_card_eq_count101 (B : ℕ → Bool) (L : ℕ) :
    (triples B L).card = count101 (List.ofFn fun i : Fin L => B i.val) := by
  change (triples B L).card = count101 (word B L)
  induction L generalizing B with
  | zero => simp [triples,word,count101]
  | succ L ih =>
    rw [triples_succ,word_succ,ih,pairs_eq]
    cases z : B 0 <;> simp [count101]

/-- Triple positions in an ordinary list, using its actual finite index range. -/
def listTriples (xs : List Bool) : Finset Triple :=
  triples (fun i => if h : i < xs.length then xs.get ⟨i,h⟩ else false) xs.length

theorem listTriples_card (xs : List Bool) : (listTriples xs).card = count101 xs := by
  rw [listTriples,triples_card_eq_count101]
  have same : (fun i : Fin xs.length =>
      if h : i.val < xs.length then xs.get ⟨i.val,h⟩ else false) = xs.get := by
    funext i
    exact dif_pos i.isLt
  rw [same,List.ofFn_get]

/-- The change of the literal triple count under a single adjacent exchange. -/
theorem listTriples_swap (l r : List Bool) :
    ((listTriples (l++false::true::r)).card : ℤ) - (listTriples (l++true::false::r)).card =
      (l.count true : ℤ)-r.count true := by
  simpa only [listTriples_card] using swap101 l r

/-- Once the adjacent polynomial difference is known, the excess at every list
counts its actual finite triples. -/
theorem gap_from_swap (P : List Bool → ℤ)
    (swap : ∀ l r, P (l++false::true::r)-P (l++true::false::r) =
      16*((l.count true:ℤ)-r.count true)) (xs : List Bool) :
    P xs-P (sortedWord xs) = 16*((listTriples xs).card : ℤ) := by
  rw [listTriples_card]
  exact swap_to_grouped P swap xs

end WangSorting.SecondBoundary.TripleCard
