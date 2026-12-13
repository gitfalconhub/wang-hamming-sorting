import MapTail
import SeriesWeights

/-! Unfold the consecutive unflagged part, one position at a time.
The branch retaining a flag does not change the order. A scalar choice
removes one position, reducing both rank and order. The terminal slot
list may have zero lengths anywhere. -/
noncomputable section
namespace Wang.TerminalFold

open PowerSeries Wang.MapTail Wang.FoldScale Wang.SeriesWeights Wang.LaurentSign
  WangSorting.JointWeights WangSorting.IntervalCone
set_option maxHeartbeats 1600000

def val (m : ℕ) (f l : List ℕ) : PowerSeries L :=
  F (C z) X (arg z) m f l

def U : PowerSeries L := 1+X
def invU : PowerSeries L := PowerSeries.mk (fun i : ℕ => (-1 : L)^i)

theorem inv_mul : invU * U = 1 := by
  rw [mul_comm, U, add_mul, one_mul]
  ext i
  rw [map_add]
  cases i with
  | zero =>
    rw [X_zero, add_zero, invU, coeff_mk, pow_zero]
    simp
  | succ i =>
    rw [coeff_succ_X_mul, invU, coeff_mk, coeff_mk, pow_succ]
    simp

theorem U_ne : U ≠ 0 := by
  intro he
  have h := inv_mul
  rw [he, mul_zero] at h
  exact zero_ne_one h

def red (d m : ℕ) (f l : List ℕ) : PowerSeries L :=
  invU^d * U^l.length * val m f l

/-- The ordinary-to-flagged letter identity, separated from its iteration. -/
def one_slot : Prop := ∀ (m : ℕ) (f : List ℕ) (k : ℕ) (l : List ℕ),
  U * val (m+1) f (k::l) =
    val (m+1) (f++[k]) l + C (geom z k) * (X * val m f l)

theorem stretch_val (m : ℕ) (f : List ℕ) :
    stretch (val m [] f) = F (C z) (X^2) (stretch (arg z)) m [] f := by
  let g : PowerSeries L →+* PowerSeries L :=
    (PowerSeries.expand (R := L) 2 (by decide)).toRingHom
  have hc : g (C z) = C z := by exact PowerSeries.expand_C 2 (by decide) z
  have hx : g X = X^2 := by simp [g]
  change g (F (C z) X (arg z) m [] f) = F (C z) (X^2) (g (arg z)) m [] f
  rw [map_F, hc, hx]

theorem flags_only (d m : ℕ) (f : List ℕ) (hlen : f.length = m+d) :
    val m f [] = U^d * stretch (val m [] f) := by
  have hs := all_flag (C z) (X : PowerSeries L) (stretch (arg z)) f m
    (by omega) U_ne
  rw [← arg_fold z, show f.length-m=d by omega] at hs
  rw [stretch_val]
  simpa only [val, F, List.map_nil, List.prod_nil, mul_one, one_mul, U] using hs

theorem red_nil (d m : ℕ) (f : List ℕ) (hlen : f.length = m+d) :
    red d m f [] = stretch (val m [] f) := by
  rw [red, List.length_nil, pow_zero, mul_one, flags_only d m f hlen,
      ← mul_assoc, ← mul_pow, inv_mul, one_pow, one_mul]

theorem red_cons (step : one_slot) (d m : ℕ) (f : List ℕ) (k : ℕ) (l : List ℕ) :
    red d (m+1) f (k::l) =
      red d (m+1) (f++[k]) l + C (geom z k) * (X * red d m f l) := by
  unfold red
  rw [List.length_cons, pow_succ, ← mul_assoc (invU^d) (U^l.length) U,
      mul_assoc (invU^d * U^l.length), step m f k l]
  ring

theorem red_terminal (d m δ : ℕ) (f l : List ℕ) (hlen : l.length = d+δ%2) :
    red d m f l = U^(δ%2) * val m f l := by
  rw [red, hlen, pow_add, ← mul_assoc, ← mul_pow, inv_mul, one_pow, one_mul]

theorem take_terminal (W : ℕ → L) (d m δ e : ℕ) (f l : List ℕ)
    (hlen : l.length = d+δ%2) :
    takeW (if δ%2 = 1 then alt W else W) e (red d m f l) =
      takeW W e (val m f l) := by
  rw [red_terminal d m δ f l hlen]
  rcases (show δ%2 = 0 ∨ δ%2 = 1 by omega) with h | h
  · rw [h, if_neg (by decide), pow_zero, one_mul]
  · rw [h, if_pos rfl, pow_one, U, take_alt]

/-- The smaller-order hypothesis depends only on the number of scalar
choices and the surviving ordered list. No multiplicity formula for the
subsets is required. -/
theorem terminal (step : one_slot) (d : ℕ) (V : ℕ → L)
    (_hV : Good (Band z v 0) 2 V) (m e : ℕ) (f l : List ℕ)
    (hlen : f.length+l.length=m+d) (hem : e<m)
    (ih : ∀ b : ℕ, b ≤ e → ∀ s : List ℕ, s.length+b=m+d →
      Band z v ((s.sum:ℤ)-((m:ℤ)-b))
        (takeW (fun j => V (2*j+((e-b)%2))) ((e-b)/2) (val (m-b) [] s))) :
    Band z v ((f.sum:ℤ)+l.sum-m) (takeW V e (red d m f l)) := by
  induction l generalizing m e f with
  | nil =>
    have hf : f.length=m+d := by simpa using hlen
    have h0 := ih 0 (by omega) f (by omega)
    simp only [Nat.sub_zero, Nat.cast_zero, sub_zero] at h0
    have hs := take_stretch V (e/2) (e%2) (val m [] f) (by omega)
    rw [show 2*(e/2)+e%2=e by omega] at hs
    rw [red_nil d m f hf, hs, List.sum_nil, Nat.cast_zero, add_zero]
    exact h0
  | cons k l recL =>
    rw [List.length_cons] at hlen
    cases m with
    | zero => omega
    | succ m =>
      rw [red_cons step, take_add, take_C]
      apply Band.add
      · have hlen' : (f++[k]).length + l.length = (m+1)+d := by
          rw [List.length_append, List.length_singleton]
          omega
        have hf := recL (m+1) e (f++[k]) hlen' hem ih
        simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.cast_zero, zero_add,
          Nat.cast_add, add_assoc] at hf ⊢
        exact hf
      · cases e with
        | zero =>
          rw [take_X_zero, mul_zero]
          exact Band.zero _
        | succ e =>
          rw [take_X]
          have hs := recL m e f (by omega) (by omega) (fun b hb s ht => by
            have hchild := ih (b+1) (by omega) s (by omega)
            rw [show e+1-(b+1)=e-b by omega,
                show m+1-(b+1)=m-b by omega,
                show ((m+1:ℕ):ℤ)-((b+1:ℕ):ℤ)=(m:ℤ)-b by omega] at hchild
            exact hchild)
          have hp := Band.mul (Band.geom (z:=z) (v:=v) k) hs
          rw [List.sum_cons]
          convert hp using 1
          omega

#print axioms inv_mul
#print axioms stretch_val
#print axioms flags_only
#print axioms red_nil
#print axioms red_cons
#print axioms red_terminal
#print axioms take_terminal
#print axioms terminal
end Wang.TerminalFold
