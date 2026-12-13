import Cyclic
import TerminalFold
import EncodedSeries
import JointRanks

/-! Weighted coefficients on cyclic lists, with the flags written first. -/
noncomputable section
namespace Wang.CyclicTerms
open PowerSeries Wang.MapTail Wang.SeriesWeights Wang.LaurentSign Wang.Cyclic
  Wang.TerminalFold WangSorting.JointWeights WangSorting.IntervalCone
set_option maxHeartbeats 1800000
abbrev Pos := Band z v
abbrev Wt := ℕ → L
def G (W : Wt) (e m : ℕ) (f l : List ℕ) := takeW W e (val m f l)
def J (W : Wt) (e m : ℕ) (f l : List ℕ) := takeW W e (X * val m f l)

theorem pos_extend {a b : ℤ} {p q : L} (h : Pos a p) (g : Pos b q)
    {c : ℤ} (e : c=a+b) : Pos c (p*q) := by rw [e]; exact Band.mul h g

theorem pos_geom (k : ℕ) : Pos ((k:ℤ)-1) (geom z k) := Band.geom k

theorem pos_prod (l : List ℕ) :
    Pos ((l.sum:ℤ)-l.length) ((l.map (geom z)).prod) := by
  induction l with
  | nil =>
    simpa [Pos] using Band.shift (z:=z) (v:=v) 0
  | cons k l ih =>
    rw [List.map_cons,List.prod_cons,List.length_cons,List.sum_cons]
    exact pos_extend (pos_geom k) ih (by omega)

theorem one_slot_proved : one_slot := by
  intro m f k l
  rw [U,val,one_slot_F,← show C (geom z k) = geom (C z) k by simp [geom]]
  rfl

theorem high_G (W : Wt) (e m : ℕ) (f : List ℕ) (i j k : ℕ) (l : List ℕ) :
    G W e (m+2) f ((j+i)::j::k::l) =
      geom z j * G W e (m+1) (f++[j+i]) (k::l) +
      z^j * (G W e (m+2) f ((i+k)::l) +
        (geom z i*geom z k) * J W e m f (0::l)) := by
  simp only [G,J,val]
  rw [high]
  have cg (k : ℕ) : geom (C z) k = C (geom z k) := by simp [geom]
  rw [cg,cg,cg, ← map_pow, take_add,take_C,take_C,take_add,
      mul_assoc X, ← map_mul, mul_assoc X, mul_left_comm X, take_C]

theorem low_G (W : Wt) (e m : ℕ) (i j k : ℕ) (l : List ℕ) :
    G W e (m+2) [] (j::(j+i)::(l++[k])) =
      geom z j * G W e (m+1) [j+i] (l++[k]) +
      z^j * (G W e (m+2) [] ((k+i)::l) +
        (geom z k*geom z i) * J W e m [] (0::l)) := by
  simp only [G,J,val]
  rw [lowPlain]
  have cg (k : ℕ) : geom (C z) k = C (geom z k) := by simp [geom]
  rw [cg,cg,cg, ← map_pow, take_add,take_C,take_C,take_add,
      mul_assoc X, ← map_mul, mul_assoc X, mul_left_comm X, take_C]

theorem flag_G (W : Wt) (e m : ℕ) (f : List ℕ) (i j k : ℕ) (l : List ℕ) :
    G W e (m+1) (f++[k]) (j::(j+i)::l) =
      geom z j * G W e m (f++[k]++[j+i]) l +
      z^j * (G W e (m+1) (f++[k+i]) l +
        geom z i * J W e m f (k::0::l)) := by
  simp only [G,J,val]
  rw [lowFlag]
  have cg (k : ℕ) : geom (C z) k = C (geom z k) := by simp [geom]
  rw [cg,cg, ← map_pow, take_add,take_C,take_C,take_add,
      mul_comm X (C _),mul_assoc (C _),take_C]

theorem at_zero (W : Wt) (m : ℕ) (f l : List ℕ) :
    G W 0 m f l = W 0 * F z 0 (z-1) m f l := by
  have h := map_F constantCoeff (C z) X (arg z) m f l
  rw [constantCoeff_C,constantCoeff_X,const_arg] at h
  simp only [G,val,takeW,conv,Nat.zero_add,Finset.sum_range_one,
    Nat.sub_zero,coeff_zero_eq_constantCoeff_apply,h]

theorem rank_one_G (W : Wt) (f l : List ℕ) (ho : (f.length+l.length)%2=1) :
    G W 0 1 f l = W 0 * geom z (f.sum+l.sum) := by
  rw [at_zero,base_rank z _ _ _ ho]
  intro he
  have hx : Polynomial.toLaurent (Polynomial.X : P) = Polynomial.toLaurent (1:P) :=
    by rw [map_one]; exact sub_eq_zero.mp he
  have hb := Polynomial.toLaurent_injective hx
  have hc := congrArg (Polynomial.eval (0:ℤ)) hb
  simp at hc

theorem drop_G (W : Wt) (m : ℕ) (f l : List ℕ) :
    G W 0 m f l = G W 0 m [] (f++l) := by
  rw [at_zero,at_zero,base_drop]

theorem take_const (W : Wt) (c : L) (e : ℕ) :
    takeW W e (C c) = W e * c := by
  simp [takeW,conv,coeff_C]

theorem take_large (W : Wt) (p : PowerSeries L) (e n : ℕ) (h : e < n) :
    takeW W e (X^n*p) = 0 := by
  induction e generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n => rw [pow_succ',mul_assoc,take_X_zero]
  | succ e ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [pow_succ',mul_assoc,take_X]
      exact ih _ (by omega)

theorem top_G (W : Wt) (e : ℕ) (f l : List ℕ) (he : e < 2*f.length+l.length) :
    G W e (f.length+l.length) f l = W e * ((f++l).map (geom z)).prod := by
  rw [G,val,TopSlot.top, add_mul,one_mul,take_add,take_large _ _ _ _ he,add_zero]
  have hh : ((f++l).map (geom (C z))).prod = C ((f++l).map (geom z)).prod := by
    generalize f++l = Ls
    induction Ls with
    | nil => simp
    | cons a r ih =>
      rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,ih,map_mul]
      simp [geom]
  rw [hh,take_const]

#print axioms high_G
#print axioms low_G
#print axioms flag_G
#print axioms rank_one_G
#print axioms drop_G
#print axioms top_G
#print axioms one_slot_proved
end Wang.CyclicTerms
