import WangSorting.SixRunFormalFour
import WangSorting.LongRun
import WangSorting.RunProfiles

namespace WangSorting.CoreCertificate
open WangSorting.RunProfiles WangSorting.LongRun WangSorting.SixRunFormal WangSorting.TraceBridge

/-- The all-even-cutoff four-run theorem stated in positive run-profile coordinates. -/
theorem four_run_gap (ls : List Nat) (k r : Nat) (hk : k % 2 = 0)
    (hlen : ls.length = 4) (hpos : ∀ a ∈ ls, 0 < a) (hp : 2*r < ls.sum) :
    0 ≤ gap (word true ls) k r := by
  rcases ls with _ | ⟨a, ls⟩
  · simp at hlen
  simp only [List.length_cons] at hlen
  rcases ls with _ | ⟨b, ls⟩
  · simp at hlen
  simp only [List.length_cons] at hlen
  rcases ls with _ | ⟨c, ls⟩
  · simp at hlen
  simp only [List.length_cons] at hlen
  rcases ls with _ | ⟨d, ls⟩
  · simp at hlen
  simp only [List.length_cons] at hlen
  have hnil : ls=[] := List.length_eq_zero_iff.mp (by omega)
  subst ls
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hpos a (by simp)))
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hpos b (by simp)))
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hpos c (by simp)))
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hpos d (by simp)))
  let xs := word true [a+1,b+1,c+1,d+1]
  have count := cyclic_four_run_sorting [] xs a b c d k r (by rw [List.append_nil]; rfl) hk (by simpa [xs] using hp)
  rw [gap,sub_nonneg]
  unfold value
  dsimp only [List.nil_append] at count
  exact_mod_cast count

/-- The all-even-cutoff six-run theorem stated in positive run-profile coordinates. -/
theorem six_run_gap (ls : List Nat) (k r : Nat) (hk : k % 2 = 0)
    (hlen : ls.length = 6) (hpos : ∀ a ∈ ls, 0 < a) (hp : 2*r < ls.sum) :
    0 ≤ gap (word true ls) k r := by
  rcases ls with _ | ⟨a, ls⟩
  · simp at hlen
  simp only [List.length_cons] at hlen
  rcases ls with _ | ⟨b, ls⟩
  · simp at hlen
  simp only [List.length_cons] at hlen
  rcases ls with _ | ⟨c, ls⟩
  · simp at hlen
  simp only [List.length_cons] at hlen
  rcases ls with _ | ⟨d, ls⟩
  · simp at hlen
  simp only [List.length_cons] at hlen
  rcases ls with _ | ⟨e, ls⟩
  · simp at hlen
  simp only [List.length_cons] at hlen
  rcases ls with _ | ⟨f, ls⟩
  · simp at hlen
  simp only [List.length_cons] at hlen
  have hnil : ls=[] := List.length_eq_zero_iff.mp (by omega)
  subst ls
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hpos a (by simp)))
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hpos b (by simp)))
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hpos c (by simp)))
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hpos d (by simp)))
  obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hpos e (by simp)))
  obtain ⟨f,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hpos f (by simp)))
  let xs := word true [a+1,b+1,c+1,d+1,e+1,f+1]
  have count := cyclic_six_run_sorting [] xs a b c d e f k r (by rw [List.append_nil]; rfl) hk (by simpa [xs] using hp)
  rw [gap,sub_nonneg]
  unfold value
  dsimp only [List.nil_append] at count
  exact_mod_cast count

end WangSorting.CoreCertificate
