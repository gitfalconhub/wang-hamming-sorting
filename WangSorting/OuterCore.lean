import WangSorting.SharpCore
import WangSorting.SingletonReduction

namespace WangSorting.RunReduction

open WangSorting.Flips WangSorting.RunProfiles WangSorting.LongRun

/-- For a center with at least twice the radius in circular changes, it suffices
to prove the comparison for the two indicated alternating centers.
All proper high-change profiles reduce to those or to midpoint equality. -/
theorem outer_from_alternating
    (alternating : ∀ (m d : Nat), (m=2*d+2 ∨ m=2*d+4) →
      0 ≤ gap (word true (List.replicate m 1)) 4 d)
    (d : Nat) (ls : List Nat) (hm : 2*d ≤ ls.length) (he : ls.length%2=0)
    (hpos : ∀ l ∈ ls, 0 < l) (hp : 2*d < ls.sum) :
    0 ≤ gap (word true ls) 4 d := by
  by_cases hbound : ls.length ≤ 4+2*d
  · apply reduce_to_capped_profiles true d 1 ls.length (by decide) _ _ ls rfl hpos hp
    · intro left right L H hl hr Hcap Hp
      have hcap : max 1 (d+1-(left.length+1+right.length)/2) ≤ L := by
        rw [H]
        apply max_le Hcap
        omega
      exact extend_sharp_profile left right L d (H.symm ▸ he) hl hr hcap Hp
    · intro base hlen small proper
      have hrep : base = List.replicate base.length 1 :=
        List.eq_replicate_length.mpr (fun l hl => by have := small l hl; omega)
      have hsum : base.sum=base.length := by
        conv_lhs => rw [hrep]
        simp
      have hh := alternating base.length d (by omega)
      rw [← hrep] at hh
      exact hh
  · have hn : 0 < (word true ls).length := by simp; omega
    let _ : NeZero (word true ls).length := ⟨by omega⟩
    have hmarks := marks_even_profile true ls hn he hpos
    have hzero := volume_zero_of_many_marks (asWord (word true ls)) (k:=4) (d:=d)
      (by decide) (by omega)
    unfold gap value
    rw [hzero, Nat.cast_zero, sub_zero]
    positivity

end WangSorting.RunReduction
