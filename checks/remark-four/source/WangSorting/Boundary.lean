import WangEight.WordScan
import WangEight.Original

/-! A positional-sublist formula for each even cutoff in the original linear-word
problem. Each even set of cyclic changes has two complementary phases. Its prefix
heights give their Hamming distances without enumerating all binary words. -/
namespace WangSorting.Boundary

open Finset WangEight.Words WangEight.Cuts WangEight.Prefix

/-- Undoubled heights before each step. -/
def prefixes : List ℤ → ℤ → List ℤ
  | [], _ => []
  | t :: ts, p => p :: prefixes ts (p+t)

/-- The contribution of a single list of selected heights in cyclic order. -/
def cutScore (n k d : ℕ) (b : ℤ) (l : List ℤ) : ℕ :=
  if l.length % 2 = 0 ∧ l.length ≤ k ∧
      ((n : ℤ) - 2*d ≤ |b - 2 * reverseAlt l 0|) then 1 else 0

private theorem mask_sums {n} (t : Fin n → ℤ) (f : List ℤ → ℕ) (p : ℤ) :
    (∑ c : Fin n → Bool, f (marked (List.ofFn fun i => (c i,t i)) p)) =
      ((prefixes (List.ofFn t) p).sublists.map f).sum := by
  induction n generalizing p f with
  | zero => simp [marked,prefixes]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)),
        Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
      marked, Bool.false_eq_true, if_true, if_false, prefixes]
    have e := ((List.sublists_cons_perm_append p (prefixes (List.ofFn fun i => t i.succ) (p+t 0))).map f).sum_eq
    simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def] at e
    rw [e, ← ih (fun i => t i.succ) f, ← ih (fun i => t i.succ) (fun l => f (p :: l))]
    exact Nat.add_comm _ _

private theorem phaseSum {n d : ℕ} (hd : 2*d < n+1)
    (s : Finset (Fin n)) (y : Word (n+1)) :
    (∑ a : Fin 2, if hammingDist (decode a s) y ≤ d then 1 else 0) =
    (if (((n+1 : ℕ) : ℤ)-2*d) ≤ |corr (decode 0 s) y| then 1 else 0 : ℕ) := by
  rw [Fin.sum_univ_two, show (1:Fin 2) = 1-0 by decide, decode_opposite, corr_eq_distance]
  have hh := opposite_dist (decode 0 s) y
  simp only [le_abs']
  split_ifs <;> omega

private theorem marked_corr {n} (c : Finset (Fin (n+1))) (y : Word (n+1)) :
    |total y - 2 * reverseAlt (marked (items y (flags _ c)) 0) 0| =
      |corr (decode 0 (stripSeam c)) y| := by
  let x := decode 0 (stripSeam c)
  let bits := flags (n+1) c
  have hx (i : Fin n) : bits i.succ = decide (x i.castSucc ≠ x i.succ) := by
    have he := changes_decode (0 : Fin 2) (stripSeam c)
    have h1 : i ∈ changes x ↔ x i.castSucc ≠ x i.succ := by simp [changes]
    rw [show changes x = stripSeam c from he] at h1
    change decide (i.succ ∈ c) = _
    have h := (show i ∈ stripSeam c ↔ i.succ ∈ c by simp [stripSeam]).symm.trans h1
    by_cases h0 : i.succ ∈ c
    · simp [h0, h.mp h0]
    · simp [h0, mt h.mpr h0]
  have eq := corr_scan x y bits hx
  rw [scan, scan_fold] at eq
  simp only [← List.ofFn_comp', List.sum_ofFn, zero_add] at eq
  have h := congrArg abs eq
  have hs : |spin (x (Fin.last n))| = 1 := by unfold spin; split <;> decide
  simpa only [abs_mul, hs, one_mul, total, items, bits, x] using h

/-- All positive lengths, all proper radii, and every even linear cutoff. -/
theorem volume_eq_sum {n k d : ℕ} (hk : k % 2 = 0) (hd : 2*d < n+1)
    (y : Word (n+1)) :
    WangEight.Original.volume (n+1) k d y =
      ((prefixes (spins y) 0).sublists.map (cutScore (n+1) k d (total y))).sum := by
  rw [← WangEight.Original.volume_eq]
  unfold volume
  rw [Finset.card_filter, ← Equiv.sum_comp (wordEquiv n).symm, Fintype.sum_prod_type,
    Finset.sum_comm]
  change (∑ s : Finset (Fin n), ∑ a : Fin 2,
    if (changes (decode a s)).card ≤ k ∧ hammingDist (decode a s) y ≤ d then 1 else 0) = _
  simp only [changes_decode]
  rw [show spins y = List.ofFn (fun i => spin (y i)) from rfl, ← mask_sums]
  rw [← Equiv.sum_comp (flags (n+1))]
  let f (c : Finset (Fin (n+1))) := cutScore (n+1) k d (total y) (marked (items y (flags _ c)) 0)
  change _ = ∑ c : Finset (Fin (n+1)), f c
  have skip (c : Finset (Fin (n+1))) (h : c.card % 2 ≠ 0) : f c = 0 := by
    simp [f,cutScore,marked_card,h]
  calc
    _ = ∑ s : Finset (Fin n), f (addSeam s) := by
      apply sum_congr rfl
      intro s _
      have cc := card_addSeam s
      have ck : (addSeam s).card ≤ k ↔ s.card ≤ k := by omega
      simp only [f,cutScore,marked_card,seam_even,true_and,ck,marked_corr,strip_add]
      by_cases hs : s.card ≤ k
      · simpa [hs] using phaseSum hd s y
      · simp [hs]
    _ = ∑ c : {c : Finset (Fin (n+1)) // c.card % 2 = 0}, f c.val :=
      Equiv.sum_comp (evenCutEquiv n) (fun c => f c.val)
    _ = _ := by
      rw [← Finset.subtype_univ, Finset.sum_subtype_eq_sum_filter, Finset.sum_filter]
      apply sum_congr rfl
      intro c _
      by_cases h : c.card % 2 = 0 <;> simp [h,skip]

end WangSorting.Boundary
