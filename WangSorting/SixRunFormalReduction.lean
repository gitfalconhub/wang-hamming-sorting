import WangSorting.SixRunFormalLift
import WangSorting.SixRunFormalVolume

namespace WangSorting.SixRunFormal

open WangSorting.RunDifferences
variable {R : Type*} [CommRing R]

private def slotA (b c d e f : Mat R) : Mat R →ₗ[R] R where
  toFun m := traceGap m b c d e f
  map_add' := by
    intros
    simp [traceGap, add_mul, Matrix.trace_add]
    ring
  map_smul' := by
    intros
    simp [traceGap, Matrix.trace_smul, smul_eq_mul, mul_sub]

private def slotB (a c d e f : Mat R) : Mat R →ₗ[R] R where
  toFun m := traceGap a m c d e f
  map_add' := by
    intros
    simp [traceGap, add_mul, mul_add, Matrix.trace_add]
    ring
  map_smul' := by
    intros
    simp [traceGap, Matrix.trace_smul, smul_eq_mul, mul_sub]

private def slotC (a b d e f : Mat R) : Mat R →ₗ[R] R where
  toFun m := traceGap a b m d e f
  map_add' := by
    intros
    simp [traceGap, add_mul, mul_add, Matrix.trace_add]
    ring
  map_smul' := by
    intros
    simp [traceGap, Matrix.trace_smul, smul_eq_mul, mul_sub]

private def slotD (a b c e f : Mat R) : Mat R →ₗ[R] R where
  toFun m := traceGap a b c m e f
  map_add' := by
    intros
    simp [traceGap, add_mul, mul_add, Matrix.trace_add]
    ring
  map_smul' := by
    intros
    simp [traceGap, Matrix.trace_smul, smul_eq_mul, mul_sub]

private def slotE (a b c d f : Mat R) : Mat R →ₗ[R] R where
  toFun m := traceGap a b c d m f
  map_add' := by
    intros
    simp [traceGap, add_mul, mul_add, Matrix.trace_add]
    ring
  map_smul' := by
    intros
    simp [traceGap, Matrix.trace_smul, smul_eq_mul, mul_sub]

private def slotF (a b c d e : Mat R) : Mat R →ₗ[R] R where
  toFun m := traceGap a b c d e m
  map_add' := by
    intros
    simp [traceGap, mul_add, Matrix.trace_add]
    ring
  map_smul' := by
    intros
    simp [traceGap, Matrix.trace_smul, smul_eq_mul, mul_sub]

/-- For all six coordinates at once, verifying a length-graded additive property of
neutral traces suffices for actual transfers whenever shifted intervals preserve it. -/
theorem reduce_six (q t : R) (P : Nat → R → Prop) (zero : ∀ n, P n 0)
    (add : ∀ n a b, P n a → P n b → P n (a+b))
    (shift : ∀ n h a, P n a → P (n+h+2) ((q*t^2*WangSorting.SixRun.interval q (h+1))*a))
    (seeds : ∀ a b c d e f : Nat, P (a+b+c+d+e+f+6)
      (traceGap (neutral true t q a) (neutral false t q b) (neutral true t q c)
        (neutral false t q d) (neutral true t q e) (neutral false t q f)))
    (a b c d e f : Nat) :
    P (a+b+c+d+e+f+6)
      (traceGap ((transfer true t q)^(a+1)) ((transfer false t q)^(b+1))
        ((transfer true t q)^(c+1)) ((transfer false t q)^(d+1))
        ((transfer true t q)^(e+1)) ((transfer false t q)^(f+1))) := by
  have h1 (a b c d e f : Nat) : P (a+b+c+d+e+f+6)
      (traceGap ((transfer true t q)^(a+1)) (neutral false t q b) (neutral true t q c) (neutral false t q d) (neutral true t q e) (neutral false t q f)) := by
    have h := promote_coordinate q t true (b+c+d+e+f+6)
      (slotA (neutral false t q b) (neutral true t q c) (neutral false t q d) (neutral true t q e) (neutral false t q f)) P zero add shift (fun j => by
        simpa [slotA,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
          (seeds j b c d e f)) a
    simpa [slotA,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
  have h2 (a b c d e f : Nat) : P (a+b+c+d+e+f+6)
      (traceGap ((transfer true t q)^(a+1)) ((transfer false t q)^(b+1)) (neutral true t q c) (neutral false t q d) (neutral true t q e) (neutral false t q f)) := by
    have h := promote_coordinate q t false (a+c+d+e+f+6)
      (slotB ((transfer true t q)^(a+1)) (neutral true t q c) (neutral false t q d) (neutral true t q e) (neutral false t q f)) P zero add shift (fun j => by
        simpa [slotB,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
          (h1 a j c d e f)) b
    simpa [slotB,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
  have h3 (a b c d e f : Nat) : P (a+b+c+d+e+f+6)
      (traceGap ((transfer true t q)^(a+1)) ((transfer false t q)^(b+1)) ((transfer true t q)^(c+1)) (neutral false t q d) (neutral true t q e) (neutral false t q f)) := by
    have h := promote_coordinate q t true (a+b+d+e+f+6)
      (slotC ((transfer true t q)^(a+1)) ((transfer false t q)^(b+1)) (neutral false t q d) (neutral true t q e) (neutral false t q f)) P zero add shift (fun j => by
        simpa [slotC,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
          (h2 a b j d e f)) c
    simpa [slotC,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
  have h4 (a b c d e f : Nat) : P (a+b+c+d+e+f+6)
      (traceGap ((transfer true t q)^(a+1)) ((transfer false t q)^(b+1)) ((transfer true t q)^(c+1)) ((transfer false t q)^(d+1)) (neutral true t q e) (neutral false t q f)) := by
    have h := promote_coordinate q t false (a+b+c+e+f+6)
      (slotD ((transfer true t q)^(a+1)) ((transfer false t q)^(b+1)) ((transfer true t q)^(c+1)) (neutral true t q e) (neutral false t q f)) P zero add shift (fun j => by
        simpa [slotD,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
          (h3 a b c j e f)) d
    simpa [slotD,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
  have h5 (a b c d e f : Nat) : P (a+b+c+d+e+f+6)
      (traceGap ((transfer true t q)^(a+1)) ((transfer false t q)^(b+1)) ((transfer true t q)^(c+1)) ((transfer false t q)^(d+1)) ((transfer true t q)^(e+1)) (neutral false t q f)) := by
    have h := promote_coordinate q t true (a+b+c+d+f+6)
      (slotE ((transfer true t q)^(a+1)) ((transfer false t q)^(b+1)) ((transfer true t q)^(c+1)) ((transfer false t q)^(d+1)) (neutral false t q f)) P zero add shift (fun j => by
        simpa [slotE,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
          (h4 a b c d j f)) e
    simpa [slotE,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
  have h6 (a b c d e f : Nat) : P (a+b+c+d+e+f+6)
      (traceGap ((transfer true t q)^(a+1)) ((transfer false t q)^(b+1)) ((transfer true t q)^(c+1)) ((transfer false t q)^(d+1)) ((transfer true t q)^(e+1)) ((transfer false t q)^(f+1))) := by
    have h := promote_coordinate q t false (a+b+c+d+e+6)
      (slotF ((transfer true t q)^(a+1)) ((transfer false t q)^(b+1)) ((transfer true t q)^(c+1)) ((transfer false t q)^(d+1)) ((transfer true t q)^(e+1))) P zero add shift (fun j => by
        simpa [slotF,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
          (h5 a b c d e j)) f
    simpa [slotF,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
  exact h6 a b c d e f

end WangSorting.SixRunFormal
