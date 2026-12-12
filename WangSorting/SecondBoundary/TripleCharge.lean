import Mathlib.Tactic

namespace WangSorting.SecondBoundary.TripleCharge

open Finset

abbrev Ends := ℕ × ℕ
abbrev Triple := ℕ × ℕ × ℕ
abbrev Mark := (Σ _ : Ends, ℕ)

/-- Endpoints are the flanking one sites. The tested interval occupies the open
interval between them; its first and last sites are both zero in the core. -/
def Aligned (B : ℕ → Bool) (L : ℕ) (e : Ends) : Prop :=
  e.1+2 ≤ e.2 ∧ e.2 < L ∧ B e.1 = true ∧ B (e.1+1) = false ∧
    B (e.2-1) = false ∧ B e.2 = true

def triples (B : ℕ → Bool) (L : ℕ) : Finset Triple :=
  ((range L) ×ˢ ((range L) ×ˢ (range L))).filter fun (a,b,c) =>
    a<b ∧ b<c ∧ B a=true ∧ B b=false ∧ B c=true

/-- Positions where the interval word (one inside, zero outside) differs from B. -/
def errors (B : ℕ → Bool) (L : ℕ) (e : Ends) : Finset ℕ :=
  (range L).filter fun i => B i ≠ decide (e.1 < i ∧ i < e.2)

private def charge : Mark → ℕ × Triple
  | ⟨(l,r),i⟩ =>
    if i ≤ l then (0,i,l+1,r)
    else if r ≤ i then (2,l,r-1,i)
    else (1,l,i,r)

private def recover (t : ℕ × Triple) : Mark :=
  let (tag,a,b,c) := t
  if tag=0 then ⟨(b-1,c),a⟩
  else if tag=2 then ⟨(a,b+1),c⟩
  else ⟨(a,c),b⟩

private theorem recover_charge (l r i : ℕ) (h : l+2 ≤ r) :
    recover (charge ⟨(l,r),i⟩) = ⟨(l,r),i⟩ := by
  by_cases h₁ : i ≤ l
  · simp [charge,recover,h₁]
  by_cases h₂ : r ≤ i
  · have hr : r-1+1=r := by omega
    simp [charge,recover,h₁,h₂,hr]
  · simp [charge,recover,h₁,h₂]

private theorem mem_triples {B : ℕ → Bool} {L a b c : ℕ}
    (ab : a<b) (bc : b<c) (cl : c<L) (ha : B a=true) (hb : B b=false) (hc : B c=true) :
    (a,b,c) ∈ triples B L := by
  simp [triples,ab,bc,cl,ha,hb,hc,show a<L by omega,show b<L by omega]

private theorem charge_valid {B : ℕ → Bool} {L l r i : ℕ}
    (alignment : Aligned B L (l,r)) (error : i ∈ errors B L (l,r)) :
    charge ⟨(l,r),i⟩ ∈ (range 3) ×ˢ triples B L := by
  obtain ⟨width,rl,bl,bl1,br1,br⟩ := alignment
  change l+2 ≤ r at width
  change r < L at rl
  obtain ⟨bound,miss⟩ := mem_filter.mp error
  have il := mem_range.mp bound
  change B i ≠ decide (l < i ∧ i < r) at miss
  by_cases left : i ≤ l
  · have one : B i = true := by
      have := show ¬ l < i by omega
      simpa [this] using miss
    rw [charge,if_pos left,mem_product]
    exact ⟨show 0 ∈ range 3 by decide,mem_triples (by omega) (by omega) rl one bl1 br⟩
  by_cases right : r ≤ i
  · have one : B i = true := by
      have := show ¬ i < r by omega
      simpa [this] using miss
    rw [charge,if_neg left,if_pos right,mem_product]
    exact ⟨show 2 ∈ range 3 by decide,mem_triples (by omega) (by omega) il bl br1 one⟩
  · have li : l < i := by omega
    have ir : i < r := by omega
    have zero : B i=false := by simpa [li,ir] using miss
    rw [charge,if_neg left,if_neg right,mem_product]
    exact ⟨show 1 ∈ range 3 by decide,mem_triples li ir rl bl zero br⟩

/-- Simultaneously charge all Hamming errors of any set of whole-gap intervals
to at most three labeled copies of the core's actual 101 subsequences. -/
theorem total_errors_le_three_triples (B : ℕ → Bool) (L : ℕ) (A : Finset Ends)
    (aligned : ∀ e ∈ A, Aligned B L e) :
    ∑ e ∈ A, (errors B L e).card ≤ 3*(triples B L).card := by
  let source : Finset Mark := A.sigma (fun e => errors B L e)
  let target := (range 3) ×ˢ triples B L
  have maps : Set.MapsTo charge source target := by
    rintro ⟨⟨l,r⟩,i⟩ hx
    obtain ⟨hA,he⟩ := mem_sigma.mp hx
    exact charge_valid (aligned _ hA) he
  have inj : (source : Set Mark).InjOn charge := by
    rintro ⟨⟨l,r⟩,i⟩ h₁ ⟨⟨u,v⟩,j⟩ h₂ eq
    have a := (aligned _ (mem_sigma.mp h₁).1).1
    have b := (aligned _ (mem_sigma.mp h₂).1).1
    exact (recover_charge l r i a).symm.trans ((congrArg recover eq).trans (recover_charge u v j b))
  simpa [source,target,card_sigma] using card_le_card_of_injOn charge maps inj

/-- Every near-maximizing single-interval prefix contributes its actual
distance m. No sign assumption on an individual boundary is needed. -/
theorem uniform_errors_le_three_triples (B : ℕ → Bool) (L m : ℕ) (A : Finset Ends)
    (aligned : ∀ e ∈ A, Aligned B L e)
    (uniform : ∀ e ∈ A, (errors B L e).card = m) :
    m*A.card ≤ 3*(triples B L).card := by
  have total := total_errors_le_three_triples B L A aligned
  rw [sum_congr rfl uniform] at total
  simpa [Nat.mul_comm] using total

abbrev Incident (i : ℕ) (t : Triple) : Prop := i=t.1 ∨ i=t.2.1 ∨ i=t.2.2

def through (B : ℕ → Bool) (L i : ℕ) : Finset Triple :=
  (triples B L).filter (Incident i)

def away (B : ℕ → Bool) (L i : ℕ) : Finset Triple :=
  (triples B L).filter fun t => ¬ Incident i t

private def locate (i : ℕ) (t : Triple) : ℕ × Triple :=
  (if i = t.1 then 0 else if i = t.2.1 then 1 else 2,t)

private theorem locate_charge (l r i : ℕ) (h : l+2 ≤ r) :
    locate i (charge ⟨(l,r),i⟩).2 = charge ⟨(l,r),i⟩ ∧
    Incident i (charge ⟨(l,r),i⟩).2 := by
  by_cases left : i ≤ l
  · simp [charge,left,locate,Incident]
  by_cases right : r ≤ i
  · have h₁ : i ≠ l := by omega
    have h₂ : i ≠ r-1 := by omega
    simp [charge,left,right,locate,Incident,h₁,h₂]
  · have h₁ : i ≠ l := by omega
    simp [charge,left,right,locate,Incident,h₁]

/-- A fixed marked error labels itself by its position in the 101 triple.
The interval is therefore recoverable without any auxiliary tag. -/
theorem intervals_le_through (B : ℕ → Bool) (L i : ℕ) (A : Finset Ends)
    (aligned : ∀ e ∈ A, Aligned B L e)
    (marked : ∀ e ∈ A, i ∈ errors B L e) :
    A.card ≤ (through B L i).card := by
  let f := fun e : Ends => (charge ⟨e,i⟩).2
  have maps : Set.MapsTo f A (through B L i) := by
    rintro ⟨l,r⟩ he
    have a := aligned _ he
    exact mem_filter.mpr ⟨(mem_product.mp (charge_valid a (marked _ he))).2,
      (locate_charge l r i a.1).2⟩
  have inj : (A : Set Ends).InjOn f := by
    rintro ⟨l,r⟩ he ⟨u,v⟩ hg eq
    have a := (aligned _ he).1
    have b := (aligned _ hg).1
    have same := (locate_charge l r i a).1.symm.trans
      ((congrArg (locate i) eq).trans (locate_charge u v i b).1)
    have whole := (recover_charge l r i a).symm.trans
      ((congrArg recover same).trans (recover_charge u v i b))
    exact congrArg Sigma.fst whole
  exact card_le_card_of_injOn f maps inj

theorem uniform_second_charge (B : ℕ → Bool) (L d i : ℕ) (A : Finset Ends)
    (aligned : ∀ e ∈ A, Aligned B L e)
    (uniform : ∀ e ∈ A, (errors B L e).card = d+1)
    (marked : ∀ e ∈ A, i ∈ errors B L e) :
    (d+1)*A.card ≤ 3*(triples B L).card ∧ A.card ≤ (through B L i).card ∧
      (triples B L).card = (away B L i).card+(through B L i).card := by
  refine ⟨uniform_errors_le_three_triples B L (d+1) A aligned uniform,
    intervals_le_through B L i A aligned marked,?_⟩
  simpa [away,through,Nat.add_comm] using
    ((triples B L).card_filter_add_card_filter_not (Incident i)).symm

/-- Coordinate in a word containing one extra bit at site i. -/
def skipSite (i j : ℕ) := if j < i then j else j+1
private def pullSite (i j : ℕ) := if j < i then j else j-1
private def mapTriple (f : ℕ → ℕ) (t : Triple) : Triple := (f t.1,f t.2.1,f t.2.2)

private theorem skip_strict (i : ℕ) : StrictMono (skipSite i) := by
  intro a b h
  simp only [skipSite]
  split_ifs <;> omega

private theorem pull_skip (i j : ℕ) : pullSite i (skipSite i j) = j := by
  simp only [pullSite,skipSite]
  split_ifs <;> omega

private theorem skip_pull (i j : ℕ) (h : i ≠ j) : skipSite i (pullSite i j) = j := by
  simp only [pullSite,skipSite]
  split_ifs <;> omega

private theorem skip_ne (i j : ℕ) : i ≠ skipSite i j := by
  unfold skipSite
  split <;> omega

private theorem triple_spec {B : ℕ → Bool} {L a b c : ℕ} :
    (a,b,c) ∈ triples B L ↔ a < b ∧ b < c ∧ c < L ∧ B a=true ∧ B b=false ∧ B c=true := by
  constructor
  · intro h
    have hm := mem_filter.mp h
    exact ⟨hm.2.1,hm.2.2.1,mem_range.mp (mem_product.mp (mem_product.mp hm.1).2).2,
      hm.2.2.2⟩
  · rintro ⟨ab,bc,hc,ha,hb,h⟩
    exact mem_triples ab bc hc ha hb h

/-- Deleting the marked position identifies all avoiding triples with actual
triples in the shortened word, including insertion at either endpoint. -/
theorem away_eq_deleted (B : ℕ → Bool) (L i : ℕ) (site : i ≤ L) :
    (away B (L+1) i).card = (triples (B ∘ skipSite i) L).card := by
  symm
  apply card_nbij' (mapTriple (skipSite i)) (mapTriple (pullSite i))
  · rintro ⟨a,b,c⟩ ht
    obtain ⟨ab,bc,cl,ha,hb,hc⟩ := triple_spec.mp ht
    have hl : skipSite i c < L+1 := by unfold skipSite; split <;> omega
    exact mem_filter.mpr ⟨mem_triples (skip_strict i ab) (skip_strict i bc) hl ha hb hc,
      by simp [Incident,mapTriple,skip_ne]⟩
  · rintro ⟨a,b,c⟩ ht
    obtain ⟨ht,avoid⟩ := mem_filter.mp ht
    obtain ⟨ab,bc,cl,ha,hb,hc⟩ := triple_spec.mp ht
    have na : i ≠ a := fun h => avoid (Or.inl h)
    have nb : i ≠ b := fun h => avoid (Or.inr (Or.inl h))
    have nc : i ≠ c := fun h => avoid (Or.inr (Or.inr h))
    have hab : pullSite i a < pullSite i b := (skip_strict i).lt_iff_lt.mp
      (by simpa [skip_pull i a na,skip_pull i b nb] using ab)
    have hbc : pullSite i b < pullSite i c := (skip_strict i).lt_iff_lt.mp
      (by simpa [skip_pull i b nb,skip_pull i c nc] using bc)
    have hl : pullSite i c < L := by unfold pullSite; split <;> omega
    apply mem_triples hab hbc hl
    · simpa [Function.comp_apply,skip_pull i a na]
    · simpa [Function.comp_apply,skip_pull i b nb]
    · simpa [Function.comp_apply,skip_pull i c nc]
  · rintro ⟨a,b,c⟩ _
    simp [mapTriple,pull_skip]
  · rintro ⟨a,b,c⟩ ht
    have avoid := (mem_filter.mp ht).2
    have na : i ≠ a := fun h => avoid (Or.inl h)
    have nb : i ≠ b := fun h => avoid (Or.inr (Or.inl h))
    have nc : i ≠ c := fun h => avoid (Or.inr (Or.inr h))
    simp [mapTriple,skip_pull i a na,skip_pull i b nb,skip_pull i c nc]

end WangSorting.SecondBoundary.TripleCharge
