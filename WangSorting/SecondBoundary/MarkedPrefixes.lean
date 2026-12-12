import WangSorting.DynamicSlopeCompression

namespace WangSorting.SecondBoundary.MarkedPrefixes

open Finset

/-- A prefix with an arbitrary site singled out. Every bit on either side is free. -/
abbrev Marked (l r : ℕ) := (Fin l → Bool) × Bool × (Fin r → Bool)

def oldBits {l r} (x : Marked l r) : List Bool :=
  List.ofFn x.1 ++ [x.2.1] ++ List.ofFn x.2.2

def newBits {l r} (x : Marked l r) (b : Bool) : List Bool :=
  List.ofFn x.1 ++ [x.2.1,b] ++ List.ofFn x.2.2

/-- Hamming distance split across the left sites, marked site, and right sites. -/
def distance {l r} (x B : Marked l r) : ℕ :=
  hammingDist x.1 B.1 + (if x.2.1 = B.2.1 then 0 else 1) + hammingDist x.2.2 B.2.2

def newDistance {l r} (x B : Marked l r) (b : Bool) : ℕ :=
  distance x B + if b = B.2.1 then 0 else 1

def inSlab (a n d : ℕ) : Prop := d < a ∧ a+d < n

/-- The last fallback bit differs before and after insertion when the new bit is
independently chosen. It agrees along the duplication injection. -/
def zeroEnds {l r} (x : Marked l r) (last : Bool) : Prop :=
  (List.ofFn x.1).head?.getD x.2.1 = false ∧
  (List.ofFn x.2.2).getLast?.getD last = false

noncomputable def oldPrefixes {l r} (B : Marked l r) (n d k : ℕ) : Finset (Marked l r) := by
  classical
  exact univ.filter fun x => zeroEnds x x.2.1 ∧
    WangEight.Original.jumps (asWord (oldBits x)) = k ∧ inSlab (distance x B) n d

noncomputable def newPrefixes {l r} (B : Marked l r) (n d k : ℕ) : Finset (Marked l r × Bool) := by
  classical
  exact univ.filter fun z => zeroEnds z.1 z.2 ∧
    WangEight.Original.jumps (asWord (newBits z.1 z.2)) = k ∧
    inSlab (newDistance z.1 B z.2) (n+1) d

/-- All saturated zero-suffix corrections across the complementary slab are
monotone under duplication. Works at every cutoff and also for a one-shell slab. -/
theorem saturated_slab_mono {l r} (B : Marked l r) (n d k : ℕ) :
    (oldPrefixes B n d k).card ≤ (newPrefixes B n d k).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun x => (x,x.2.1))
  · intro x hx
    change x ∈ oldPrefixes B n d k at hx
    simp only [oldPrefixes,mem_filter,mem_univ,true_and] at hx
    obtain ⟨ends, jumps, lo, hi⟩ := hx
    change (x,x.2.1) ∈ newPrefixes B n d k
    simp only [newPrefixes,mem_filter,mem_univ,true_and]
    refine ⟨ends, ?_, ?_⟩
    · unfold newBits oldBits at *
      exact (DynamicSlope.jumps_duplicate (List.ofFn x.1) (List.ofFn x.2.2) x.2.1).trans jumps
    · unfold inSlab newDistance
      split <;> omega
  · intro x _ y _ h
    exact congrArg Prod.fst h

def pack {l r} (x : Marked l r) : Fin (l+(r+1)) → Bool :=
  Fin.append x.1 (Fin.cons x.2.1 x.2.2)

def packTwo {l r} (x : Marked l r) (b : Bool) : Fin (l+(r+2)) → Bool :=
  Fin.append x.1 (Fin.cons x.2.1 (Fin.cons b x.2.2))

private def oldEquiv (l r : ℕ) : Marked l r ≃ (Fin (l+(r+1)) → Bool) where
  toFun := pack
  invFun f := (fun i => f (i.castAdd _), f (Fin.natAdd l 0), fun i => f (Fin.natAdd l i.succ))
  left_inv x := by ext <;> simp [pack]
  right_inv f := by
    funext i
    induction i using Fin.addCases with
    | left i => simp [pack]
    | right j => cases j using Fin.cases <;> simp [pack]

private def newEquiv (l r : ℕ) : (Marked l r × Bool) ≃ (Fin (l+(r+2)) → Bool) where
  toFun z := packTwo z.1 z.2
  invFun f := ((fun i => f (i.castAdd _), f (Fin.natAdd l 0),
    fun i => f (Fin.natAdd l i.succ.succ)), f (Fin.natAdd l (Fin.succ 0)))
  left_inv x := by ext <;> simp [packTwo]
  right_inv f := by
    funext i
    induction i using Fin.addCases with
    | left i => simp [packTwo]
    | right j =>
      cases j using Fin.cases with
      | zero => simp [packTwo]
      | succ j => cases j using Fin.cases <;> simp [packTwo]

private theorem ham_append {l r} (a b : Fin l → Bool) (c e : Fin r → Bool) :
    hammingDist (Fin.append a c) (Fin.append b e) = hammingDist a b + hammingDist c e := by
  simp [hammingDist,Finset.card_filter,Fin.sum_univ_add]

private theorem ham_cons {r} (a b : Bool) (c e : Fin r → Bool) :
    hammingDist (Fin.cons (α := fun _ : Fin (r+1) => Bool) a c) (Fin.cons (α := fun _ : Fin (r+1) => Bool) b e) = (if a=b then 0 else 1) + hammingDist c e := by
  simp [hammingDist,Finset.card_filter,Fin.sum_univ_succ]

private theorem head_split (u v : List Bool) (a : Bool) :
    (u++a::v).head? = some (u.head?.getD a) := by cases u <;> rfl

private theorem last_split (u v : List Bool) (a : Bool) :
    (u++[a]++v).getLast? = some (v.getLast?.getD a) := by
  cases v with
  | nil => simp
  | cons b v =>
    rw [List.getLast?_append_of_ne_nil _ (by simp)]
    rw [List.getLast?_eq_some_getLast (l := b::v) (by simp)]
    rfl

/-- Literal prefixes of the prescribed length, tested by Mathlib's Hamming distance
and the original linear jump count. -/
noncomputable def literal {m} (B : Fin m → Bool) (n d k : ℕ) : Finset (Fin m → Bool) := by
  classical
  exact univ.filter fun x => (List.ofFn x).head? = some false ∧
    (List.ofFn x).getLast? = some false ∧
    WangEight.Original.jumps (asWord (List.ofFn x)) = k ∧ inSlab (hammingDist x B) n d

private theorem old_card {l r} (B : Marked l r) (n d k : ℕ) :
    (oldPrefixes B n d k).card = (literal (pack B) n d k).card := by
  classical
  apply Finset.card_equiv (oldEquiv l r)
  intro x
  change x ∈ oldPrefixes B n d k ↔ pack x ∈ literal (pack B) n d k
  simp only [oldPrefixes,literal,mem_filter,mem_univ,true_and]
  simp only [pack,List.ofFn_fin_append,
    List.ofFn_cons,ham_append,ham_cons,oldBits,zeroEnds,distance,head_split,Option.some.injEq]
  have hj := congrArg (fun t : List Bool => WangEight.Original.jumps (asWord t))
    (show List.ofFn (pack x) = oldBits x by
      rw [pack,List.ofFn_fin_append,List.ofFn_cons,oldBits,List.append_assoc,List.singleton_append])
  change WangEight.Original.jumps (asWord (List.ofFn (Fin.append x.1 (Fin.cons x.2.1 x.2.2)))) =
    WangEight.Original.jumps (asWord (List.ofFn x.1 ++ [x.2.1] ++ List.ofFn x.2.2)) at hj
  rw [hj]
  have last := last_split (List.ofFn x.1) (List.ofFn x.2.2) x.2.1
  simp only [List.append_assoc,List.singleton_append] at last ⊢
  rw [last]
  simp [and_assoc, Nat.add_assoc]

private theorem new_card {l r} (B : Marked l r) (n d k : ℕ) :
    (newPrefixes B n d k).card = (literal (packTwo B B.2.1) (n+1) d k).card := by
  classical
  apply Finset.card_equiv (newEquiv l r)
  intro x
  change x ∈ newPrefixes B n d k ↔ packTwo x.1 x.2 ∈ literal (packTwo B B.2.1) (n+1) d k
  simp only [newPrefixes,literal,mem_filter,mem_univ,true_and]
  simp only [packTwo,List.ofFn_fin_append,
    List.ofFn_cons,ham_append,ham_cons,newBits,zeroEnds,newDistance,distance,head_split,Option.some.injEq]
  have hj := congrArg (fun t : List Bool => WangEight.Original.jumps (asWord t))
    (show List.ofFn (packTwo x.1 x.2) = newBits x.1 x.2 by
      rw [packTwo,List.ofFn_fin_append,List.ofFn_cons,List.ofFn_cons,newBits,List.append_assoc]
      rfl)
  change WangEight.Original.jumps (asWord (List.ofFn (Fin.append x.1.1 (Fin.cons x.1.2.1 (Fin.cons x.2 x.1.2.2))))) =
    WangEight.Original.jumps (asWord (List.ofFn x.1.1 ++ [x.1.2.1,x.2] ++ List.ofFn x.1.2.2)) at hj
  rw [hj]
  have last := last_split (List.ofFn x.1.1++[x.1.2.1]) (List.ofFn x.1.2.2) x.2
  simp only [List.append_assoc,List.cons_append,List.nil_append] at last ⊢
  rw [last]
  simp [and_assoc, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem saturated_literal_mono {l r} (B : Marked l r) (n d k : ℕ) :
    (literal (pack B) n d k).card ≤ (literal (packTwo B B.2.1) (n+1) d k).card := by
  rw [← old_card, ← new_card]
  exact saturated_slab_mono B n d k

end WangSorting.SecondBoundary.MarkedPrefixes
