import TraceFour

/-! # Three marks in the ordinary trace

Only the constant and linear change coefficients survive. To avoid division,
the linear coefficient is multiplied by 1-q before the three arcs are
combined. Summing in the radius restores the original cumulative count. -/

namespace WangSorting.TraceThree

open Polynomial Finset WangSorting.TraceWords WangSorting.TraceBridge
  WangSorting.RunDifferences WangSorting.TraceFour WangSorting.PairChord

section Algebra

variable {R : Type*} [CommRing R] (t q : R)

/-- E is the constant part. F is the linear coefficient multiplied by 1-q. -/
def Jet (M E F : Mat R) :=
  ∃ U V : Mat R, M = E + t • U ∧ (1-q) • U = F + t • V

theorem jet_mul {A B E F G H : Mat R} (ha : Jet t q A E F) (hb : Jet t q B G H) :
    Jet t q (A*B) (E*G) (F*G+E*H) := by
  obtain ⟨U,V,hu,hv⟩ := ha
  obtain ⟨W,Z,hw,hz⟩ := hb
  refine ⟨U*B+E*W,V*B+F*W+E*Z,?_,?_⟩
  · rw [hu,add_mul,smul_mul_assoc,hw]
    simp only [mul_add,mul_smul_comm,smul_add]
    abel
  · rw [smul_add,← smul_mul_assoc,← mul_smul_comm,hv,hz,add_mul,mul_add,hw]
    simp only [mul_add,mul_smul_comm,smul_mul_assoc,smul_add]
    abel

def diag (x y : R) : Mat R := !![x,0;0,y]
def off (v : R) : Mat R := !![0,q*v;v,0]

private theorem plain_mul {A B : Mat R} {a b c e : R}
    (ha : Jet t q A (diag a b) (off q (a-b)))
    (hb : Jet t q B (diag c e) (off q (c-e))) :
    Jet t q (A*B) (diag (a*c) (b*e)) (off q (a*c-b*e)) := by
  have hd : diag a b * diag c e = diag (a*c) (b*e) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diag,Matrix.mul_apply,Fin.sum_univ_two]
  have ho : off q (a-b)*diag c e + diag a b * off q (c-e) = off q (a*c-b*e) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diag,off] <;> ring
  simpa only [hd,ho] using jet_mul t q ha hb

private theorem false_jet :
    Jet t q (transfer false t q) (diag 1 q) (off q (1-q)) := by
  refine ⟨off q 1,0,?_,?_⟩ <;> ext i j <;>
    fin_cases i <;> fin_cases j <;> simp [diag,off,transfer]
  ring

private theorem true_jet :
    Jet t q (adj t q) (diag q 1) (off q (q-1)) := by
  refine ⟨off q (-1),0,?_,?_⟩ <;> ext i j <;>
    fin_cases i <;> fin_cases j <;> simp [diag,off,adj]
  ring

def plain (xs : List Bool) := mass t q (xs.map some)

/-- To first order an arbitrary unmarked arc depends only on its two counts. -/
theorem plain_jet (xs : List Bool) :
    Jet t q (plain t q xs) (diag (q^xs.count true) (q^xs.count false))
      (off q (q^xs.count true - q^xs.count false)) := by
  induction xs with
  | nil =>
    refine ⟨0,0,?_,?_⟩ <;> ext i j <;>
      fin_cases i <;> fin_cases j <;> simp [plain,mass,diag,off]
  | cons b xs ih =>
    cases b with
    | false =>
      simpa [plain,mass,pow_succ'] using plain_mul t q (false_jet t q) ih
    | true =>
      simpa [plain,mass,pow_succ'] using plain_mul t q (true_jet t q) ih

def arcMat (xs : List Bool) := marked q * plain t q xs

private theorem arc_jet (xs : List Bool) :
    Jet t q (arcMat t q xs)
      (marked q * diag (q^xs.count true) (q^xs.count false))
      (marked q * off q (q^xs.count true - q^xs.count false)) := by
  have hm : Jet t q (marked q) (marked q) 0 := ⟨0,0,by simp,by simp⟩
  simpa [arcMat] using jet_mul t q hm (plain_jet t q xs)

def kernel (a b c e f g : R) : R :=
  b*c*f + a*e*f + a*c*g - (a*e*g + b*c*g + b*e*f)

private theorem three_constant (a b c e f g : R) :
    Matrix.trace (marked q * diag a b * (marked q * diag c e) *
      (marked q * diag f g)) = 0 := by
  change (∑ i : Fin 2, _ ) = _
  simp [marked,diag,Fin.sum_univ_two]

private theorem three_linear (a b c e f g : R) :
    Matrix.trace (
       (marked q * off q (a-b) * (marked q * diag c e) +
        marked q * diag a b * (marked q * off q (c-e))) * (marked q * diag f g) +
        marked q * diag a b * (marked q * diag c e) * (marked q * off q (f-g))) =
      (1+q)^4 * kernel a b c e f g := by
  change (∑ i : Fin 2, _ ) = _
  simp [marked,diag,off,Fin.sum_univ_two,kernel]
  ring

def triple (a b c : List Bool) := Matrix.trace (arcMat t q a * arcMat t q b * arcMat t q c)

def signed (a b c : List Bool) :=
  kernel (q^a.count true) (q^a.count false) (q^b.count true)
    (q^b.count false) (q^c.count true) (q^c.count false)

/-- No inverse powers and no assumptions on the three arcs are used. -/
theorem triple_expansion (a b c : List Bool) :
    ∃ e : R, (1-q)*triple t q a b c = t*((1+q)^4 * signed q a b c) + t^2*e := by
  obtain ⟨U,V,hu,hv⟩ := jet_mul t q
    (jet_mul t q (arc_jet t q a) (arc_jet t q b)) (arc_jet t q c)
  have hv' := congrArg Matrix.trace hv
  rw [Matrix.trace_add,three_linear,Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul] at hv'
  refine ⟨Matrix.trace V, ?_⟩
  rw [triple,hu,Matrix.trace_add,three_constant,zero_add,Matrix.trace_smul,smul_eq_mul,
    mul_left_comm,hv']
  unfold signed
  ring

end Algebra

def pos (a b c : List Bool) := a.count false + b.count true + c.count true
def neg (a b c : List Bool) := a.count true + b.count false + c.count false

/-- Coefficients of (1+q)^4/(1-q)^2, extended by zero to negative indices. -/
def V (x : ℤ) : ℤ :=
  if x < 0 then 0 else if x = 0 then 1 else if x = 1 then 6
    else if x = 2 then 17 else 16*(x-1)

private theorem V_step (x : ℤ) : V x = V (x-1) + bin4 x := by
  unfold V bin4
  split_ifs <;> omega

def value (a b c : List Bool) (d : ℕ) :=
  V ((d:ℤ) - pos a b c) + V ((d:ℤ) - pos b c a) + V ((d:ℤ) - pos c a b) -
    (V ((d:ℤ) - neg a b c) + V ((d:ℤ) - neg b c a) + V ((d:ℤ) - neg c a b))

theorem accumulate (p : Enumerator) (d : ℕ) :
    (∑ r ∈ range (d+1), box 1 r ((1-X)*p)) = box 1 d p := by
  have h (u : ℕ) : box 1 (u+1) (X*p) = box 1 u p := by
    rw [box_apply,box_apply,sum_range_succ']
    simp [coeff_X_mul]
  induction d with
  | zero => simp [sub_mul,box_apply]
  | succ d ih =>
    rw [sum_range_succ,ih,sub_mul,one_mul,map_sub,h]
    abel

private theorem term_sum (a d : ℕ) :
    (∑ r ∈ range (d+1), box 0 r (term a)) = V ((d:ℤ) - a) := by
  induction d with
  | zero =>
    rw [sum_range_one,term_value,V_step]
    have hx : V (((0:ℕ):ℤ) - a - 1) = 0 := by unfold V; rw [if_pos (by omega)]
    rw [hx,zero_add]
  | succ d ih =>
    rw [sum_range_succ,ih,term_value,V_step ((d.succ:ℤ)-a)]
    congr 2
    omega

private theorem signed_terms (a b c : List Bool) :
    (1+X)^4 * signed (X : Enumerator) a b c =
      term (pos a b c) + term (pos b c a) + term (pos c a b) -
      (term (neg a b c) + term (neg b c a) + term (neg c a b)) := by
  simp only [term,pos,neg,signed,kernel,pow_add]
  ring

/-- Exact signed coefficient for the three successive unmarked interiors.
The numerator contributes three positive terms and three negative terms. -/
theorem triple_value (a b c : List Bool) (d : ℕ) :
    box 1 d (triple T X a b c) = value a b c d := by
  obtain ⟨e,he⟩ := triple_expansion T (X : Enumerator) a b c
  have he' (r : ℕ) : box 1 r ((1-X)*triple T X a b c) = box 0 r ((1+X)^4*signed X a b c) := by
    rw [he,map_add,box_high 1 r 2 (by decide),add_zero]
    simpa only [pow_one] using box_shift 1 r 1 (by decide) ((1+X)^4*signed X a b c)
  rw [← accumulate]
  simp only [he',signed_terms,map_sub,map_add,sum_sub_distrib,sum_add_distrib,term_sum,value]

theorem mass_append {R : Type*} [CommRing R] (t q : R) (a b : Mask) :
    mass t q (a ++ b) = mass t q a * mass t q b := by
  induction a with
  | nil => simp [mass]
  | cons u a ih => rcases u with _|(_|_) <;> simp [mass,ih,mul_assoc]

/-- Split just after the first marked site, or take all bits when no mark remains. -/
def cut : Mask → List Bool × Mask
  | [] => ([],[])
  | none :: cs => ([],cs)
  | some b :: cs => (b :: (cut cs).1, (cut cs).2)

theorem cut_split (cs : Mask) (n : ℕ) (h : cs.count none = n+1) :
    cs = (cut cs).1.map some ++ (none :: (cut cs).2) ∧ (cut cs).2.count none = n := by
  induction cs with
  | nil => simp at h
  | cons u cs ih =>
    cases u with
    | none => simpa [cut] using h
    | some b =>
      have h' : cs.count none = n+1 := by simpa using h
      obtain ⟨he,hn⟩ := ih h'
      simpa [cut,hn] using he

theorem cut_last (cs : Mask) (h : cs.count none = 0) :
    cs = (cut cs).1.map some := by
  induction cs with
  | nil => rfl
  | cons u cs ih =>
    cases u with
    | none => simp at h
    | some b => simpa [cut] using ih (by simpa using h)

def maskValue (d : ℕ) (cs : Mask) :=
  let a := cut cs
  let b := cut a.2
  let c := cut b.2
  value b.1 c.1 ((cut c.2).1 ++ a.1) d

private theorem rotated {R : Type*} [CommRing R] (t q : R) (a b c e : List Bool) :
    Matrix.trace (mass t q (a.map some ++ (none :: (b.map some ++
      (none :: (c.map some ++ (none :: e.map some))))))) = triple t q b c (e ++ a) := by
  rw [mass_append,Matrix.trace_mul_comm]
  simp only [triple,arcMat,plain,List.map_append,mass_append,mass,mul_assoc]

/-- This holds even for adjacent marks, or a mark at either endpoint. -/
theorem mask_value (cs : Mask) (h : cs.count none = 3) (d : ℕ) :
    box 1 d (Matrix.trace (mass T X cs)) = maskValue d cs := by
  obtain ⟨ha,hu⟩ := cut_split cs 2 h
  obtain ⟨hb,hv⟩ := cut_split (cut cs).2 1 hu
  obtain ⟨hc,hw⟩ := cut_split (cut (cut cs).2).2 0 hv
  have he := cut_last _ hw
  have heq : cs = (cut cs).1.map some ++ (none :: ((cut (cut cs).2).1.map some ++
      (none :: ((cut (cut (cut cs).2).2).1.map some ++
      (none :: (cut (cut (cut (cut cs).2).2).2).1.map some))))) := by
    exact ha.trans (congrArg (fun u => (cut cs).1.map some ++ (none :: u))
      (hb.trans (congrArg (fun v => (cut (cut cs).2).1.map some ++ (none :: v))
        (hc.trans (congrArg (fun w => (cut (cut (cut cs).2).2).1.map some ++ (none :: w)) he)))))
  conv_lhs => rw [heq,rotated,triple_value]
  rfl

private theorem sum_masks (cs : List Mask) (d : ℕ) :
    box 1 d (Matrix.trace ((cs.map (mass T X)).sum)) =
    (cs.map (fun c => box 1 d (Matrix.trace (mass T X c)))).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp only [List.map_cons,List.sum_cons,Matrix.trace_add,map_add,ih]

/-- The complete three-mark contribution in the ordinary volume identity. -/
theorem part_three (xs : List Bool) (d : ℕ) :
    part 4 d xs 3 = ((masks xs 3).map (maskValue d)).sum := by
  unfold part
  rw [grade_masks,show 4 - 3 = (1 : ℕ) by rfl,sum_masks]
  apply congrArg List.sum
  apply List.map_congr_left
  intro cs hcs
  exact mask_value cs (mask_spec xs 3 cs hcs).1 d

/-- The directed edge before moving incident-triple terms into the pair price. -/
def raw (m x : ℤ) := V (x+1) - V (1-m-x)

def offset (h : ℤ) (a : List Bool) := 1 + (a.count true : ℤ) - a.count false - h

theorem value_edges (a b c : List Bool) (d : ℕ) (m h : ℤ)
    (hm : m = 3 + (a.length : ℤ) + b.length + c.length - 2*d - 1)
    (hh : h = 3 + (a.count true : ℤ) + b.count true + c.count true - 1 - d) :
    value a b c d = raw m (offset h a) + raw m (offset h b) + raw m (offset h c) := by
  have ha := word_length_counts a
  have hb := word_length_counts b
  have hc := word_length_counts c
  unfold value raw
  rw [show (d:ℤ)-pos a b c = offset h a+1 by unfold pos offset; omega,
      show (d:ℤ)-pos b c a = offset h b+1 by unfold pos offset; omega,
      show (d:ℤ)-pos c a b = offset h c+1 by unfold pos offset; omega,
      show (d:ℤ)-neg a b c = 1-m-offset h a by unfold neg offset; omega,
      show (d:ℤ)-neg b c a = 1-m-offset h b by unfold neg offset; omega,
      show (d:ℤ)-neg c a b = 1-m-offset h c by unfold neg offset; omega]
  abel

/-- The two orientation corrections are charged once per incident third site. -/
theorem raw_shifted (m x : ℤ) :
    raw m x = ShiftedSites.edge m x +
      (4-ShiftedSites.S x) + (4-ShiftedSites.S (1-m-x)) := by
  have hp (z : ℤ) : V (z+1) = ShiftedSites.U z + (4-ShiftedSites.S z) := by
    unfold V ShiftedSites.U ShiftedSites.S
    split_ifs <;> omega
  have hn (z : ℤ) : -V z = ShiftedSites.V z + (4-ShiftedSites.S z) := by
    unfold V ShiftedSites.V ShiftedSites.S
    split_ifs <;> omega
  rw [raw,sub_eq_add_neg,hp,hn,ShiftedSites.edge]
  abel

end WangSorting.TraceThree
