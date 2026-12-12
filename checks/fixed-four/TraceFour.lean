import TraceWords
import ShiftedSites

/-! # Four marked sites in the original trace

A mask is the center with four chosen true positions changed to none.
At change degree zero after removing the four marked factors, the state
flips exactly at the chosen positions. The two starting states account
for the two binomial tails in the shifted deficit. -/

namespace WangSorting.TraceFour

open Polynomial Finset WangSorting.TraceWords WangSorting.TraceBridge
  WangSorting.RunDifferences WangSorting.PairChord

abbrev Mask := List (Option Bool)

/-- Keep every position. A chosen true site becomes none. -/
def masks : List Bool → ℕ → List Mask
  | [], 0 => [[]]
  | [], _+1 => []
  | false :: xs, j => (masks xs j).map (some false :: ·)
  | true :: xs, 0 => (masks xs 0).map (some true :: ·)
  | true :: xs, j+1 =>
      (masks xs (j+1)).map (some true :: ·) ++ (masks xs j).map (none :: ·)

def erase (cs : Mask) : List Bool := cs.map (·.getD true)

theorem mask_spec (xs : List Bool) (j : ℕ) (cs : Mask) (hc : cs ∈ masks xs j) :
    cs.count none = j ∧ erase cs = xs := by
  induction xs generalizing j cs with
  | nil =>
    cases j with
    | zero => simp [masks] at hc; simp [hc,erase]
    | succ j => simp [masks] at hc
  | cons b xs ih =>
    cases b with
    | false =>
      obtain ⟨ds,hd,rfl⟩ := List.mem_map.mp hc
      obtain ⟨hn,he⟩ := ih j ds hd
      simp [erase] at he
      simp [erase,hn,he]
    | true =>
      cases j with
      | zero =>
        obtain ⟨ds,hd,rfl⟩ := List.mem_map.mp hc
        obtain ⟨hn,he⟩ := ih 0 ds hd
        simp [erase] at he
        simp [erase,hn,he]
      | succ j =>
        rcases List.mem_append.mp hc with h|h
        · obtain ⟨ds,hd,rfl⟩ := List.mem_map.mp h
          obtain ⟨hn,he⟩ := ih (j+1) ds hd
          simp [erase] at he
          simp [erase,hn,he]
        · obtain ⟨ds,hd,rfl⟩ := List.mem_map.mp h
          obtain ⟨hn,he⟩ := ih j ds hd
          simp [erase] at he
          simp [erase,hn,he]

section Matrix

variable {R : Type*} [CommRing R] (t q : R)

/-- Matrix product of this particular choice of marked sites. -/
def mass : Mask → Mat R
  | [] => 1
  | none :: cs => marked q * mass cs
  | some true :: cs => adj t q * mass cs
  | some false :: cs => transfer false t q * mass cs

theorem grade_masks (xs : List Bool) (j : ℕ) :
    grade t q xs j = ((masks xs j).map (mass t q)).sum := by
  induction xs generalizing j with
  | nil => cases j <;> simp [masks,mass,grade]
  | cons b xs ih =>
    cases b <;> cases j <;>
      simp [grade,masks,List.map_map,Function.comp_def,mass,ih,List.sum_map_mul_left]

end Matrix

/-- Mismatches at unmarked sites, starting in state s. -/
def cost (s : Bool) : Mask → ℕ
  | [] => 0
  | none :: cs => cost (!s) cs
  | some b :: cs => (if b = s then 0 else 1) + cost s cs

/-- The sum of the signed center steps when the state just after that site
is true. Starting in false selects arcs 1→2 and 3→4, including their first
sites and excluding their last sites. -/
def arc (s : Bool) : Mask → ℤ
  | [] => 0
  | none :: cs => (if s then 0 else 1) + arc (!s) cs
  | some b :: cs => (if s then (if b then 1 else -1) else 0) + arc s cs

theorem arc_unmarked (xs : List Bool) (cs : Mask) (s : Bool) :
    arc s (xs.map some ++ cs) =
      (if s then (xs.count true : ℤ) - xs.count false else 0) + arc s cs := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    cases b <;> cases s <;> simp [arc,ih] <;> ring

/-- The score on the two forward arcs in an explicitly split center. -/
theorem arc_four (a b c e f : List Bool) :
    arc false (a.map some ++ (none :: (b.map some ++ (none :: (c.map some ++
      (none :: (e.map some ++ (none :: f.map some)))))))) =
      (1 + (b.count true : ℤ) - b.count false) + (1 + (e.count true : ℤ) - e.count false) := by
  have hf : arc false (f.map some) = 0 := by simpa [arc] using arc_unmarked f [] false
  simp [arc_unmarked,arc,hf]
  ring

theorem cost_sum (cs : Mask) :
    cost false cs + cost true cs + cs.count none = cs.length := by
  induction cs with
  | nil => simp [cost]
  | cons a cs ih =>
    rcases a with _|(_|_) <;> simp [cost] <;> omega

theorem cost_arc (cs : Mask) (s : Bool) :
    (cost s cs : ℤ) + arc s cs + ((cs.count none + s.toNat) / 2 : ℕ) =
      ((erase cs).count true : ℤ) := by
  induction cs generalizing s with
  | nil => cases s <;> simp [cost,arc,erase]
  | cons a cs ih =>
    have h0 := ih false
    have h1 := ih true
    simp [erase] at h0 h1
    rcases a with _|(_|_) <;> cases s <;> simp [cost,arc,erase] <;> omega

noncomputable section

def ev : Enumerator →+* Polynomial ℤ :=
  Polynomial.mapRingHom (Polynomial.constantCoeff : Polynomial ℤ →+* ℤ)

private theorem ev_T : ev T = 0 := by simp [T,ev]

private theorem ev_X : ev X = X := by simp [ev]

theorem box_zero_congr (d : ℕ) {p q : Enumerator} (h : ev p = ev q) :
    box 0 d p = box 0 d q := by
  rw [box_apply,box_apply]
  apply sum_congr rfl
  intro j _
  have he := congrArg (fun v : Polynomial ℤ => v.coeff j) h
  simpa [ev,coeff_map] using he

def dest (cs : Mask) (s : Bool) := if cs.count none % 2 = 0 then s else !s

private theorem dest_cons (cs : Mask) (s : Bool) :
    dest (none :: cs) s = dest cs (!s) := by
  simp [dest]
  split_ifs <;> simp_all <;> omega

theorem eval_entry (cs : Mask) (s u : Bool) :
    ev (mass T X cs (if s then 1 else 0) (if u then 1 else 0)) =
    if dest cs s = u then (X : Polynomial ℤ)^cost s cs * (1+X)^cs.count none else 0 := by
  induction cs generalizing s with
  | nil => cases s <;> cases u <;> simp [mass,cost,dest]
  | cons a cs ih =>
    have h0 := ih false
    have h1 := ih true
    simp only [Bool.false_eq_true,↓reduceIte] at h0 h1
    rcases a with _|(_|_) <;> cases s <;>
      simp [mass,cost,Matrix.mul_apply,Fin.sum_univ_two,marked,adj,transfer,
        ev_T,ev_X,h0,h1,dest_cons,show ∀ b s, dest (some b :: cs) s = dest cs s by simp [dest]] <;>
      split_ifs <;> ring

def term (a : ℕ) : Enumerator := X^a * (1+X)^4

theorem eval_four (cs : Mask) (hc : cs.count none = 4) :
    ev (Matrix.trace (mass T X cs)) =
    ev (term (cost false cs) + term (cost true cs)) := by
  change ev (∑ i : Fin 2, mass T X cs i i) = _
  rw [Fin.sum_univ_two,map_add]
  have h0 := eval_entry cs false false
  have h1 := eval_entry cs true true
  simp [dest,hc] at h0 h1
  simp [h0,h1,term,ev_X]

private theorem box_power (a d : ℕ) :
    box 0 d (X^a) = if a ≤ d then 1 else 0 := by
  simpa using box_term 0 d 0 a

theorem term_value (a d : ℕ) :
    box 0 d (term a) = bin4 ((d:ℤ) - a) := by
  have he : term a = X^a + (4:ℕ) • X^(a+1) + (6:ℕ) • X^(a+2) +
      (4:ℕ) • X^(a+3) + X^(a+4) := by
    simp [term,pow_add]
    ring
  rw [he]
  simp only [map_add,map_nsmul,box_power]
  norm_num [nsmul_eq_mul]
  unfold bin4
  split_ifs <;> omega

/-- Exact grade-four density for one mask, including both initial states. -/
theorem mask_value (cs : Mask) (hc : cs.count none = 4) (d : ℕ) :
    box 0 d (Matrix.trace (mass T X cs)) =
    16 - ShiftedSites.missing4 ((cs.length : ℤ) - 2*d - 1)
      (arc false cs - (((erase cs).count true : ℤ) - 1 - d)) := by
  have hs := cost_sum cs
  have ha := cost_arc cs false
  simp [hc] at ha
  rw [box_zero_congr d (eval_four cs hc),map_add,term_value,term_value]
  unfold ShiftedSites.missing4
  rw [show (d:ℤ) - cost false cs =
        arc false cs - (((erase cs).count true : ℤ) - 1 - d) + 1 by omega,
      show (d:ℤ) - cost true cs =
        1 - ((cs.length : ℤ) - 2*d - 1) -
        (arc false cs - (((erase cs).count true : ℤ) - 1 - d)) + 1 by omega]
  ring

private theorem sum_masks (cs : List Mask) (d : ℕ) :
    box 0 d (Matrix.trace ((cs.map (mass T X)).sum)) =
    (cs.map (fun c => box 0 d (Matrix.trace (mass T X c)))).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp only [List.map_cons,List.sum_cons,Matrix.trace_add,map_add,ih]

/-- The grade-four summand from the original word-volume comparison.
No density condition, proper-radius requirement or minimum length is needed. -/
theorem part_four (xs : List Bool) (d : ℕ) :
    part 4 d xs 4 = ((masks xs 4).map (fun cs =>
      16 - ShiftedSites.missing4 ((xs.length : ℤ) - 2*d - 1)
        (arc false cs - ((xs.count true : ℤ) - 1 - d)))).sum := by
  unfold part
  rw [grade_masks,show 4 - 4 = (0 : ℕ) by rfl,sum_masks]
  apply congrArg List.sum
  apply List.map_congr_left
  intro cs hcs
  obtain ⟨hc,he⟩ := mask_spec xs 4 cs hcs
  have hl : cs.length = xs.length := by simpa [erase] using congrArg List.length he
  rw [mask_value cs hc,he,hl]

end

end WangSorting.TraceFour
