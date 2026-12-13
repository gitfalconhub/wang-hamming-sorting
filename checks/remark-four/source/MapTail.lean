import FoldScale

/-! Coefficient transport for tails of cyclic products and primed traces.
All substitutions are ring homomorphisms. No inverse or cancellation
hypotheses are needed. -/
noncomputable section

namespace Wang.MapTail
open Polynomial Wang.TraceTail Wang.EncodeTail Wang.FoldScale
  Wang.TraceSpecialization Wang.WordEncoding WangSorting.IntervalCone

variable {S T : Type*} [CommRing S] [CommRing T]

def F (z t a : S) (m : ℕ) (f l : List ℕ) :=
  tail a m (Matrix.trace (((f.map (flag (C z) (C t) X)).prod) *
    ((l.map (slot (C z) (C t) X)).prod)))

theorem strip_map (g : S →+* T) (m : ℕ) (P : Polynomial S) :
    strip m (P.map g) = (strip m P).map g := by
  ext i
  simp only [strip_coeff, coeff_map]

theorem map_tail (g : S →+* T) (a : S) (m : ℕ) (P : Polynomial S) :
    g (tail a m P) = tail (g a) m (P.map g) := by
  have he : g.comp (evalRingHom a) = (evalRingHom (g a)).comp (mapRingHom g) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp
    · simp
  rw [tail, tail, strip_map]
  exact DFunLike.congr_fun he (strip m P)

def Entries (g : S →+* T) (A : Mat₂ S) (B : Mat₂ T) :=
  ∀ i j, g (A i j) = B i j

theorem entries_one (g : S →+* T) : Entries g 1 1 := by
  intro i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem entries_mul {g : S →+* T} {A B : Mat₂ S} {D E : Mat₂ T}
    (hA : Entries g A D) (hB : Entries g B E) :
    Entries g (A * B) (D * E) := by
  intro i j
  unfold Entries at hA hB
  simp only [Matrix.mul_apply, map_sum, map_mul, hA, hB]

theorem entries_trace {g : S →+* T} {A : Mat₂ S} {B : Mat₂ T}
    (h : Entries g A B) : g A.trace = B.trace := by
  unfold Entries at h
  simp only [Matrix.trace, Matrix.diag_apply, map_sum, h]

theorem entries_prod {g : S →+* T} {A : ℕ → Mat₂ S} {B : ℕ → Mat₂ T}
    (h : ∀ n, Entries g (A n) (B n)) (l : List ℕ) :
    Entries g (l.map A).prod (l.map B).prod := by
  induction l with
  | nil => exact entries_one g
  | cons n l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    exact entries_mul (h n) ih

theorem entries_slot (g : S →+* T) (z t x : S) (n : ℕ) :
    Entries g (slot z t x n) (slot (g z) (g t) (g x) n) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [slot, geom]

theorem entries_flag (g : S →+* T) (z t x : S) (n : ℕ) :
    Entries g (flag z t x n) (flag (g z) (g t) (g x) n) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [flag, geom]

theorem map_F (g : S →+* T) (z t a : S) (m : ℕ) (f l : List ℕ) :
    g (F z t a m f l) = F (g z) (g t) (g a) m f l := by
  unfold F
  rw [map_tail]
  apply congrArg (tail (g a) m)
  have h := entries_trace (entries_mul
    (entries_prod (entries_flag (mapRingHom g) (C z) (C t) X) f)
    (entries_prod (entries_slot (mapRingHom g) (C z) (C t) X) l))
  simpa using h

theorem entries_word {g : S →+* T} {A B : Mat₂ S} {D E : Mat₂ T}
    (hA : Entries g A D) (hB : Entries g B E) (ys : List Bool) :
    Entries g (word A B ys) (word D E ys) := by
  induction ys with
  | nil => exact entries_one g
  | cons b ys ih =>
    cases b
    · exact entries_mul hA ih
    · exact entries_mul hB ih

theorem entries_primedA (g : S →+* T) (z t x : S) :
    Entries g (primedA z t x) (primedA (g z) (g t) (g x)) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [primedA]

theorem entries_primedB (g : S →+* T) (z t x : S) :
    Entries g (primedB z t x) (primedB (g z) (g t) (g x)) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [primedB]

theorem map_primed (g : S →+* T) (z t : S) (ys : List Bool) :
    (primed z t ys).map g = primed (g z) (g t) ys := by
  have h := entries_trace (entries_word
    (entries_primedA (mapRingHom g) (C z) (C t) X)
    (entries_primedB (mapRingHom g) (C z) (C t) X) ys)
  simpa [primed] using h

#print axioms strip_map
#print axioms map_tail
#print axioms entries_trace
#print axioms map_F
#print axioms map_primed

end Wang.MapTail
