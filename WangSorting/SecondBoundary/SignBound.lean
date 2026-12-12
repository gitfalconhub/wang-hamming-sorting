import Mathlib.Tactic

namespace WangSorting.SecondBoundary.SignBound

/-- The old height d+1 cannot exceed the core length L. Expressing the
suffix length M in terms of the old middle-slab width m gives this budget. -/
theorem suffix_budget (L M m d : ℕ) (len : L+M=2*d+1+m) (height : d+1 ≤ L) :
    M ≤ m+(d+1) := by omega

/-- Pay the negative two-change term by the newly created triples and the
three distinguishable ways to encode an interval mismatch in a new triple. -/
theorem interval_cost (M m d Q delta t' : ℕ) (budget : M ≤ m+(d+1))
    (marked : Q ≤ delta) (incidences : (d+1)*Q ≤ 3*t') :
    M*Q ≤ m*delta+3*t' := by
  calc
    M*Q ≤ (m+(d+1))*Q := Nat.mul_le_mul_right Q budget
    _ = m*Q+(d+1)*Q := Nat.add_mul _ _ _
    _ ≤ m*delta+3*t' := Nat.add_le_add (Nat.mul_le_mul_left m marked) incidences

/-- Quantitative cancellation after the exact slab identities have been
supplied. This also handles an empty old slab and a one-shell new slab. -/
theorem growth_of_two_boundaries (L M m d Q t t' delta f f' : ℕ)
    (oldGap newGap : ℤ) (len : L+M=2*d+1+m) (height : d+1 ≤ L)
    (mark : Q ≤ delta) (charge : (d+1)*Q ≤ 3*t') (triples : t'=t+delta)
    (lift : f ≤ f') (oldSlab : oldGap = 4*(m:ℤ)*t+f)
    (newSlab : newGap = 4*((m:ℤ)+1)*t'+f'-(M:ℤ)*Q) :
    oldGap + 3*(m:ℤ)*delta+t' ≤ newGap := by
  have cost := interval_cost M m d Q delta t' (suffix_budget L M m d len height) mark charge
  have hc : (M:ℤ)*Q ≤ (m:ℤ)*delta+3*t' := by exact_mod_cast cost
  have hf : (f:ℤ) ≤ f' := by exact_mod_cast lift
  rw [oldSlab,newSlab]
  rw [triples] at hc ⊢
  push_cast at hc ⊢
  linarith only [hc,hf]

end WangSorting.SecondBoundary.SignBound
