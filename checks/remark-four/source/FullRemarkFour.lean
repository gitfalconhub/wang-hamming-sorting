import CyclicSign
import OddRemarkFour

/-!
# Wang's fixed-weight grouping inequality

Hailin Wang, MathOverflow 491521, Remark 4. The even case is independent
of the constant-center theorem. The odd case uses Kyle Marieb's proof of
the original comparison via WangSorting.OddJoinInvolution.remark_four_odd.
The two volume and jump definitions are from @sarrazola's Left to Solve
formalization. This module is part of the gitfalconhub project.
-/
noncomputable section
namespace Wang.FixedWeight
open WangSorting Wang.CyclicSign Wang.LaurentSign Wang.SeriesWeights
  Wang.TerminalFold Wang.EncodeTail Wang.EncodedSeries Wang.UniversalGap
  Wang.PathFormula Wang.OriginalCertificate WangSorting.JointWeights
set_option maxHeartbeats 1800000

theorem encoded_joint (ys : List Bool) (b : ℕ) :
    takeW (initial z v) b (val (2*b+4) [] (encode ys)) = joint ys b := by
  unfold takeW joint conv
  refine Finset.sum_congr rfl fun i hi => ?_
  exact congrArg (fun x => initial z v (b-i)*x) (agree ys b i (by simpa using hi))

/-- The radius-independent Laurent polynomial is an interval sum. -/
theorem joint_positive (ys : List Bool) (b : ℕ) (hn : b+2 ≤ ys.length) :
    Band z v ((ys.length:ℤ) - (2*(b:ℤ)+4)) (joint ys b) := by
  have h := cyclic_positivity [] (encode ys) (2*b+4) (2*ys.length-(2*b+4)) b 4
    (initial z v) (by rw [encode_length,List.length_nil]; omega)
    (by omega) (by simp) (by simp) (by decide) (initial_good z v inv)
  rw [encoded_joint, encode_sum, List.sum_nil, Nat.cast_zero,zero_add] at h
  convert h using 1
  omega

/-- Every ordinary binary center, including the odd-length middle radius. -/
theorem even_positive (n b d : ℕ) (y : Fin n → Fin 2)
    (cutoff : 2*b+2 ≤ n-1) (proper : 2*d<n) :
    WangEight.Original.volume n (2*b+2) d y ≤
      WangEight.Original.volume n (2*b+2) d (sortedCenter y) := by
  apply sorted_volume_of_list y
  intro ys hy
  exact original_all_radii ys b (joint_positive ys b (by omega)) d (by omega)

theorem path_zero (ys : List Bool) (d : ℕ) :
    Wang.PathSums.volume (sorted ys) 0 d = Wang.PathSums.volume ys 0 d := by
  obtain ⟨F,h,_⟩ := path_formula ys (Polynomial.X : Polynomial ℤ)
  have hz := congrArg (Polynomial.eval (0 : Polynomial ℤ)) h
  simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X, zero_pow (by decide : 2≠0), mul_zero, zero_mul,
    sub_eq_zero] at hz
  simp only [Wang.PathSums.volume, Wang.PathSums.upto, Nat.zero_add, Finset.sum_range_one]
  have he (P : Polynomial (Polynomial ℤ)) : P.eval 0 = P.coeff 0 := by
    have h₀ := congrArg (Polynomial.eval (0 : Polynomial ℤ)) (Polynomial.X_mul_divX_add P)
    rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,zero_mul,zero_add,
        Polynomial.eval_C] at h₀
    exact h₀.symm
  rw [he,he] at hz
  rw [hz]

theorem zero_cutoff (n d : ℕ) (y : Fin n → Fin 2) (proper : 2*d<n) :
    WangEight.Original.volume n 0 d y ≤
      WangEight.Original.volume n 0 d (sortedCenter y) := by
  apply sorted_volume_of_list y
  intro ys hy
  have hs : 0 < (sorted ys).length := by rw [(sorted_perm ys).length_eq]; omega
  have h := path_zero ys d
  rw [original_eq _ hs _ _ rfl, original_eq ys (by omega) _ _ rfl] at h
  exact le_of_eq (Int.ofNat_inj.mp h.symm)

/-- Wang's Remark 4, with the same quantifiers, path jumps, Hamming radius
and labeled coordinates as the original Left to Solve problem. The right
hand center is the prefix of ones of the original weight. -/
theorem remark_four (n k d : ℕ) (y : Fin n → Fin 2)
    (cutoff : k ≤ n - 1) (proper : 2 * d < n) :
    OMA.S_mo_491521.volume n k d y ≤
      OMA.S_mo_491521.volume n k d (WangSorting.sortedCenter y) := by
  by_cases odd : k%2=1
  · exact WangSorting.OddJoinInvolution.remark_four_odd n k d y cutoff proper odd
  by_cases hz : k=0
  · subst k
    exact zero_cutoff n d y proper
  obtain ⟨b,rfl⟩ : ∃ b : ℕ, k=2*b+2 := ⟨k/2-1,by omega⟩
  exact even_positive n b d y cutoff proper

#print axioms encoded_joint
#print axioms joint_positive
#print axioms even_positive
#print axioms zero_cutoff
#print axioms remark_four
end Wang.FixedWeight
