import WangEight.Original
import WangEight.Cuts

namespace WangSorting.Flips

open Finset WangEight.Words

/-- A cyclic edge is indexed by its initial vertex. -/
def marks {n : Nat} [NeZero n] (y : Word n) : Finset (Fin n) :=
  univ.filter fun i => y i ≠ y (i+1)

/-- Cyclic edges with exactly one endpoint flipped. -/
def edgeBoundary {n : Nat} [NeZero n] (s : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun i => ¬ (i ∈ s ↔ i+1 ∈ s)

def admitted {n : Nat} [NeZero n] (a : Finset (Fin n)) (k : Nat) (s : Finset (Fin n)) : Prop :=
  a.card + (edgeBoundary s).card ≤ k + 2*(a ∩ edgeBoundary s).card

instance {n : Nat} [NeZero n] (a : Finset (Fin n)) (k : Nat) : DecidablePred (admitted a k) :=
  fun s => inferInstanceAs (Decidable (a.card + (edgeBoundary s).card ≤ k + 2*(a ∩ edgeBoundary s).card))

def flip {n : Nat} (y : Word n) (s : Finset (Fin n)) : Word n :=
  fun i => if i ∈ s then 1-y i else y i

end WangSorting.Flips
