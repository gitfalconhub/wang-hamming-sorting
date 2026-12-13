import WangSorting.Core

/-!
Enumerating boundary sets at cutoff four. Every index is used at most once.
The list can have repeated heights at different indices.
-/

namespace WangSorting.Four

def sumOver (f : List Int → Nat) (hs : List Int) : Nat :=
  (hs.sublists.map f).sum

/-- Number of qualifying nonconstant phases among two- and four-boundary choices. -/
def contribution (b q : Int) : List Int → Nat
  | [i, j] => score b q (j - i)
  | [i, j, k, l] => score b q (j - i + l - k)
  | _ => 0

def one (f : Int → Nat) : List Int → Nat
  | [i] => f i
  | _ => 0

def two (f : Int → Int → Nat) : List Int → Nat
  | [i,j] => f i j
  | _ => 0

def three (f : Int → Int → Int → Nat) : List Int → Nat
  | [i,j,k] => f i j k
  | _ => 0

def emptyTerm (a : Nat) (l : List Int) : Nat := if l = [] then a else 0

private theorem sum_cons (f : List Int → Nat) (a : Int) (hs : List Int) :
    sumOver f (a :: hs) = sumOver f hs + sumOver (fun l => f (a::l)) hs := by
  simpa [sumOver, List.map_append, List.sum_append, Function.comp_def] using
    ((List.sublists_cons_perm_append a hs).map f).sum_eq

private theorem sum_plus (f g : List Int → Nat) (hs : List Int) :
    sumOver (fun l => f l + g l) hs = sumOver f hs + sumOver g hs := by
  unfold sumOver
  induction hs.sublists with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_empty (a : Nat) (hs : List Int) :
    sumOver (emptyTerm a) hs = a := by
  induction hs with
  | nil => simp [sumOver, emptyTerm]
  | cons x xs ih => rw [sum_cons, ih]; simp [sumOver, emptyTerm]

private theorem sum_one (f : Int → Nat) (hs : List Int) :
    sumOver (one f) hs = (hs.map f).sum := by
  induction hs with
  | nil => simp [sumOver, one]
  | cons a xs ih =>
    rw [sum_cons, ih]
    have e : (fun l => one f (a :: l)) = emptyTerm (f a) := by
      funext l; cases l <;> rfl
    simp [e, sum_empty, Nat.add_comm]

private theorem with_one (b q h : Int) :
    (fun l => contribution b q (h :: l)) =
    (fun l => one (fun i => score b q (i - h)) l +
      three (fun i j k => score b q (i - h + k - j)) l) := by
  funext l
  rcases l with _ | ⟨a, _ | ⟨c, _ | ⟨d, _ | ⟨e, tail⟩⟩⟩⟩ <;> simp [one, three, contribution]

private theorem with_two (b q : Int) :
    (fun l => contribution b q (0 :: 1 :: l)) =
    (fun l => emptyTerm (score b q 1) l +
         two (fun i j => score b q (1 + j - i)) l) := by
  funext l
  rcases l with _ | ⟨a, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩ <;>
    simp [emptyTerm, two, contribution]

/-- Exact increment from prepending the heights 0,1 of an inserted up-down pair. -/
theorem insertion (b q : Int) (hs : List Int) :
    sumOver (contribution b q) (0 :: 1 :: hs) =
      sumOver (contribution b q) hs + score b q 1 +
      (hs.map (fun i => score b q i)).sum + (hs.map (fun i => score b q (i-1))).sum +
      sumOver (two (fun i j => score b q (1+j-i))) hs +
      sumOver (three (fun i j k => score b q (i+k-j))) hs +
      sumOver (three (fun i j k => score b q (i-1+k-j))) hs := by
  rw [sum_cons, sum_cons, sum_cons]
  simp only [with_one, with_two, sum_plus, sum_empty, sum_one, sub_zero]
  omega

end WangSorting.Four
