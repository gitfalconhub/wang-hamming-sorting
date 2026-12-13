import BalancedSign
import MapTail
import RankOne
import TopSlot
import SeriesWeights

noncomputable section
namespace Wang.Cyclic
open Polynomial Wang.TraceSpecialization Wang.TraceTail Wang.MapTail
  Wang.EncodeTail Wang.FoldScale WangSorting.IntervalCone
set_option maxHeartbeats 2200000
variable {S : Type*} [CommRing S]

theorem pair (z t x : S) (a b : ℕ) :
    slot z t x (b+a) * slot z t x b =
      (x*geom z b) • flag z t x (b+a) + z^b • (slot z t x a * slot z t x 0) ∧
    slot z t x b * slot z t x (b+a) =
      (x*geom z b) • flag z t x (b+a) + z^b • (slot z t x 0 * slot z t x a) := by
  have hz : geom z 0 = 0 := by simp [geom]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [slot,flag,Matrix.mul_apply,Fin.sum_univ_two,geom_join,pow_add,hz,← WangSorting.BalancedSign.geom_tail z a, ← WangSorting.BalancedSign.geom_tail z b] <;> ring

theorem triple (z t x : S) (a b : ℕ) :
    slot z t x a * slot z t x 0 * slot z t x b =
      slot z t x (a+b) + (x*(x*(t*geom z a*geom z b))) • slot z t x 0 ∧
    flag z t x a * slot z t x 0 * slot z t x b =
      flag z t x (a+b) + (x*(t*geom z b)) • (slot z t x a * slot z t x 0) := by
  have hz : geom z 0 = 0 := by simp [geom]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [slot,flag,Matrix.mul_apply,Fin.sum_univ_two,geom_join,pow_add,hz,← WangSorting.BalancedSign.geom_tail z a, ← WangSorting.BalancedSign.geom_tail z b] <;> ring

theorem promote (z t x : S) (a : ℕ) :
    (1+t) • slot z t x a = flag z t x a + (x*(t*geom z a)) • (1 : Mat₂ S) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slot,flag] <;> ring

def A (z t : S) (f : List ℕ) := (f.map (flag (C z) (C t) X)).prod
def B (z t : S) (l : List ℕ) := (l.map (slot (C z) (C t) X)).prod
def H (a : S) (m : ℕ) (p : Mat₂ (Polynomial S)) := tail a m p.trace

theorem as_H (z t a : S) (m : ℕ) (f l : List ℕ) :
    F z t a m f l = H a m (A z t f * B z t l) := rfl

theorem geomC (z : S) (j : ℕ) : geom (C z) j = C (geom z j) := by
  simp [geom]

theorem h_add (a : S) (m : ℕ) (P Q : Mat₂ (Polynomial S)) :
    H a m (P+Q) = H a m P + H a m Q := by rw [H,Matrix.trace_add,tail_add]; rfl

theorem h_X (a : S) (m : ℕ) (P : Mat₂ (Polynomial S)) :
    H a (m+1) ((X : Polynomial S) • P) = H a m P := by
  rw [H, Matrix.trace_smul,smul_eq_mul,tail_shift]; rfl

theorem h_C (a c : S) (m : ℕ) (P : Mat₂ (Polynomial S)) :
    H a m (C c • P) = c * H a m P := by
  rw [H, Matrix.trace_smul,smul_eq_mul,tail_mul]; rfl

theorem h_cycle (a : S) (m : ℕ) (P Q : Mat₂ (Polynomial S)) :
    H a m (P*Q) = H a m (Q*P) := by rw [H,H, Matrix.trace_mul_comm]

theorem bcons (z t : S) (i : ℕ) (l : List ℕ) :
    B z t (i::l) = slot (C z) (C t) X i * B z t l := by simp [B]
theorem asnoc (z t : S) (i : ℕ) (l : List ℕ) :
    A z t (l++[i]) = A z t l * flag (C z) (C t) X i := by simp [A]
theorem bsnoc (z t : S) (i : ℕ) (l : List ℕ) :
    B z t (l++[i]) = B z t l * slot (C z) (C t) X i := by simp [B]

theorem one_slot_F (z t a : S) (m : ℕ) (f : List ℕ) (k : ℕ) (l : List ℕ) :
    (1+t)*F z t a (m+1) f (k::l) =
    F z t a (m+1) (f++[k]) l + geom z k * (t * F z t a m f l) := by
  simp only [as_H, bcons,asnoc]
  rw [← h_C, map_add, map_one, ← mul_smul_comm, ← smul_mul_assoc, promote,
      add_mul,smul_mul_assoc,one_mul,mul_add, mul_smul_comm, h_add,
      ← mul_assoc,geomC,← map_mul C t, mul_smul,h_X,h_C]
  ring

theorem high (z t a : S) (m : ℕ) (f : List ℕ) (i j k : ℕ) (l : List ℕ) :
    F z t a (m+2) f ((j+i)::j::k::l) =
      geom z j * F z t a (m+1) (f++[j+i]) (k::l) +
      z^j * (F z t a (m+2) f ((i+k)::l) +
        (t*geom z i*geom z k) * F z t a m f (0::l)) := by
  simp only [as_H,bcons,asnoc]
  rw [← mul_assoc (slot _ _ _ (j+i)),(pair _ _ _ i j).1, add_mul,
    smul_mul_assoc,smul_mul_assoc, ← mul_assoc (slot _ _ _ i * _),
    (triple _ _ _ i k).1]
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,h_add,geomC,
    ← map_pow, ← map_mul, mul_smul,h_X,h_C,mul_assoc]

theorem lowFlag (z t a : S) (m : ℕ) (f : List ℕ) (i j k : ℕ) (l : List ℕ) :
    F z t a (m+1) (f++[k]) (j::(j+i)::l) =
      geom z j * F z t a m (f++[k]++[j+i]) l +
      z^j * (F z t a (m+1) (f++[k+i]) l +
        (t*geom z i) * F z t a m f (k::0::l)) := by
  simp only [as_H,bcons,asnoc]
  rw [← mul_assoc (slot _ _ _ j), (pair _ _ _ i j).2, add_mul, mul_add,
    mul_assoc (A z t f) (flag _ _ _ k) ((C z)^j • _ * _), ← mul_assoc (flag _ _ _ k),
    mul_smul_comm, ← mul_assoc (flag _ _ _ k), (triple _ _ _ k i).2]
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,h_add,geomC,
    ← map_pow, ← map_mul, mul_smul,h_X,h_C,mul_assoc]


theorem lowPlain (z t a : S) (m : ℕ) (i j k : ℕ) (l : List ℕ) :
    F z t a (m+2) [] (j::(j+i)::(l++[k])) =
      geom z j * F z t a (m+1) [j+i] (l++[k]) +
      z^j * (F z t a (m+2) [] ((k+i)::l) +
        (t*geom z k*geom z i) * F z t a m [] (0::l)) := by
  have empty : A z t [] = 1 := by simp [A]
  have single : A z t [j+i] = flag (C z) (C t) X (j+i) := by simp [A]
  simp only [as_H,empty, single,bcons,bsnoc, one_mul]
  rw [← mul_assoc (slot _ _ _ j), (pair _ _ _ i j).2, add_mul,
      smul_mul_assoc,smul_mul_assoc, h_add,geomC,← map_pow,mul_smul,h_X,h_C,h_C]
  rw [← mul_assoc (_ * slot _ _ _ i) (B z t l),
      h_cycle a (m+2) (_ * B z t l) (slot _ _ _ k),
      ← mul_assoc (slot _ _ _ k), ← mul_assoc (slot _ _ _ k), (triple _ _ _ k i).1]
  simp only [add_mul,smul_mul_assoc,h_add,geomC,← map_mul, mul_smul,h_X,h_C,mul_assoc]

theorem base_rank (z : S) [IsDomain S] (hn : z-1 ≠ 0)
    (f l : List ℕ) (ho : (f.length+l.length)%2=1) :
    F z 0 (z-1) 1 f l = geom z (f.sum+l.sum) := by
  have h₁ : flag (C z) (C (0:S)) X = Wang.RankOne.base (C z) X := by
    funext i
    simp [flag, Wang.RankOne.base]
  have h₂ : slot (C z) (C (0:S)) X = Wang.RankOne.base (C z) X := by
    funext i
    simp [slot, Wang.RankOne.base]
  rw [F,h₁,h₂, ← List.prod_append, ← List.map_append,
      Wang.RankOne.rank_one _ _ (by simpa using ho) hn, List.sum_append]

theorem base_drop (z : S) (m : ℕ) (f l : List ℕ) :
    F z 0 (z-1) m f l = F z 0 (z-1) m [] (f++l) := by
  have hh : flag (C z) (C (0:S)) X = slot (C z) (C (0:S)) X := by
    funext i
    simp [slot,flag]
  rw [F,F,hh,List.map_append,List.prod_append,List.map_nil,List.prod_nil,one_mul]

#print axioms lowPlain
#print axioms base_rank
#print axioms base_drop
#print axioms pair
#print axioms triple
#print axioms one_slot_F
#print axioms high
#print axioms lowFlag
end Wang.Cyclic
