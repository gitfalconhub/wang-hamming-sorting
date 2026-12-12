import ColumnExchange

/-! A sequence of site heights which rises by at most one per site can be
realized by a walk of unit steps. Mark up-steps by their departure times. -/
namespace WangSorting.SitePath

open Finset WangSorting.CrossingCount WangSorting.ColumnExchange
set_option maxHeartbeats 1200000

def stamp (site : ℕ → ℤ) (i : ℕ) := (2*(i:ℤ)-site i).toNat
def height (I : Finset ℕ) (t : ℕ) : ℤ := 2*((I.filter (· < t)).card : ℤ) - (t : ℤ)

theorem site_le (site : ℕ → ℤ) (h0 : site 0 = 0)
    (rise : ∀ i, site (i+1) ≤ site i+1) (i : ℕ) : site i ≤ (i:ℤ) := by
  induction i with
  | zero => omega
  | succ i ih => have u := rise i; omega

theorem stamp_strict (site : ℕ → ℤ) (h0 : site 0 = 0)
    (rise : ∀ i, site (i+1) ≤ site i+1) : StrictMono (stamp site) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have h := site_le site h0 rise i
  have g := rise i
  unfold stamp
  omega

/-- Descents are exactly the unmarked steps. -/
theorem height_step (I : Finset ℕ) (t : ℕ) :
    height I (t+1) = if t ∈ I then height I t+1 else height I t-1 := by
  unfold height
  by_cases h : t ∈ I
  · have e : I.filter (· < t+1) = insert t (I.filter (· < t)) := by
      ext x
      simp only [mem_insert,mem_filter]
      by_cases he : x=t
      · subst x
        simp [h]
      simp only [he, false_or, show x < t+1 ↔ x < t by omega]
    rw [if_pos h, e, card_insert_of_notMem (by simp)]
    omega
  have e : I.filter (· < t+1) = I.filter (· < t) := by
    ext x
    simp only [mem_filter]
    by_cases he : x=t
    · subst x
      simp [h]
    rw [show x < t+1 ↔ x < t by omega]
  rw [if_neg h,e]
  omega

theorem up_iff (I : Finset ℕ) (t : ℕ) : isUp (height I) t ↔ t ∈ I := by
  unfold isUp
  rw [height_step]
  by_cases h : t ∈ I
  · rw [if_pos h]
    exact iff_of_true rfl h
  rw [if_neg h]
  exact iff_of_false (by omega) h

theorem unit_path (I : Finset ℕ) (n : ℕ) : path (height I) n := by
  intro t _
  by_cases h : t ∈ I
  · exact .inl ((up_iff I t).mpr h)
  exact .inr ((height_step I t).trans (if_neg h))

/-- At time s i the marked departures already seen are those with
indices in range i. This includes the final time i = b. -/
theorem marked_prefix (s : ℕ → ℕ) (hs : StrictMono s) (b i : ℕ) (hi : i ≤ b) :
    ((range b).image s).filter (· < s i) = (range i).image s := by
  ext t
  constructor
  · intro h
    obtain ⟨u,v⟩ := mem_filter.mp h
    obtain ⟨j,_,rfl⟩ := mem_image.mp u
    exact mem_image.mpr ⟨j,mem_range.mpr (hs.lt_iff_lt.mp v),rfl⟩
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have v := mem_range.mp hj
    exact mem_filter.mpr ⟨mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩,hs v⟩

theorem height_at (site : ℕ → ℤ) (h0 : site 0 = 0)
    (rise : ∀ i, site (i+1) ≤ site i+1) (b i : ℕ) (hi : i ≤ b) :
    height ((range b).image (stamp site)) (stamp site i) = site i := by
  have hs := stamp_strict site h0 rise
  have h := site_le site h0 rise i
  unfold height
  rw [marked_prefix _ hs b i hi,card_image_of_injective _ hs.injective,card_range]
  unfold stamp
  omega

theorem up_image (s : ℕ → ℕ) (hs : StrictMono s) (s0 : s 0 = 0) (b : ℕ) :
    (Ico 1 b).image s = plus (height ((range b).image s)) 1 (s b) := by
  ext t
  unfold plus
  rw [mem_filter,up_iff]
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    obtain ⟨p,q⟩ := mem_Ico.mp hi
    have pos : s 0 < s i := hs p
    exact ⟨mem_Ico.mpr ⟨by omega,hs q⟩,mem_image.mpr ⟨i,mem_range.mpr q,rfl⟩⟩
  · rintro ⟨h,w⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp w
    have pos : s 0 < s i := by
      have := (mem_Ico.mp h).1
      omega
    exact mem_image.mpr ⟨i,mem_Ico.mpr ⟨hs.lt_iff_lt.mp pos,mem_range.mp hi⟩,rfl⟩

/-- Recover a unit walk with the specified before-up levels, excluding
the root in the internal up-step list. -/
theorem realize (site : ℕ → ℤ) (h0 : site 0 = 0) (rise : ∀ i, site (i+1) ≤ site i+1)
    (b : ℕ) (hb : 1 ≤ b) :
    ∃ (H : ℕ → ℤ) (s : ℕ → ℕ) (n : ℕ),
      path H n ∧ 1 ≤ n ∧ H 0 = 0 ∧ H 1 = 1 ∧ StrictMono s ∧
      (Ico 1 b).image s = plus H 1 n ∧
      (∀ i ∈ Ico 1 b, H (s i) = site i) ∧ H n = site b := by
  let s := stamp site
  let I := (range b).image s
  have hs : StrictMono s := stamp_strict site h0 rise
  have s0 : s 0 = 0 := by simp [s,stamp,h0]
  have sb : 0 < s b := s0 ▸ hs (show 0 < b from hb)
  have mem : 0 ∈ I := mem_image.mpr ⟨0,mem_range.mpr hb,s0⟩
  have zero : height I 0 = 0 := by simp [height]
  have one : height I 1 = 1 := by
    have h := height_step I 0
    rw [if_pos mem,zero] at h
    exact h
  exact ⟨height I,s,s b,unit_path I (s b),sb,zero,one,hs,up_image s hs s0 b,
    fun i hi => height_at site h0 rise b i (mem_Ico.mp hi).2.le,
    height_at site h0 rise b b le_rfl⟩

end WangSorting.SitePath
