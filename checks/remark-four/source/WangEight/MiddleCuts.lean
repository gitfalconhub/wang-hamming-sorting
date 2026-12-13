import WangEight.Cuts
import WangEight.Words

namespace WangEight.Cuts

open Finset WangEight.Words

/-- Middle-band membership for a complementary pair does not depend on which word is used. -/
def inBand {n : ℕ} (d : ℕ) (x y : Word n) : Prop :=
  d < hammingDist x y ∧ hammingDist x y + d < n

instance {n d} (x y : Word n) : Decidable (inBand d x y) := by unfold inBand; infer_instance

theorem decode_opposite {n : ℕ} (b : Fin 2) (s : Finset (Fin n)) :
    decode (1-b) s = opposite (decode b s) := by
  funext i
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    change _ = 1 - decode b s i.succ
    change decode (1-b) s i.castSucc = 1 - decode b s i.castSucc at ih
    simp only [decode_step, ih]
    split <;> rfl

theorem band_phase {n : ℕ} (b : Fin 2) (s : Finset (Fin n)) (d : ℕ)
    (y : Word (n+1)) : inBand d (decode b s) y ↔ inBand d (decode 0 s) y := by
  fin_cases b
  · rfl
  · change inBand d (decode (1-(0:Fin 2)) s) y ↔ _
    rw [decode_opposite]
    have h := opposite_dist (decode 0 s) y
    unfold inBand
    omega

def goodCuts {n : ℕ} (d : ℕ) (y : Word (n+1)) : Finset (Finset (Fin (n+1))) :=
  univ.filter fun c => c.card % 2 = 0 ∧ c.card ≤ 6 ∧ inBand d (decode 0 (stripSeam c)) y

theorem middle_eq_twice_goodCuts {n : ℕ} (d : ℕ) (y : Word (n+1)) :
    middle d y = 2 * (goodCuts d y).card := by
  let internal : Finset (Finset (Fin n)) :=
    univ.filter fun s => s.card ≤ 6 ∧ inBand d (decode 0 s) y
  have count : middle d y = ((univ : Finset (Fin 2)) ×ˢ internal).card := by
    apply Finset.card_equiv (wordEquiv n)
    intro x
    have hphase := band_phase (x 0) (changes x) d y
    rw [decode_changes] at hphase
    change x ∈ univ.filter _ ↔ (x 0, changes x) ∈ univ ×ˢ internal
    simp only [mem_product, internal, mem_filter, mem_univ, true_and]
    change (changes x).card ≤ 6 ∧ inBand d x y ↔ _
    exact and_congr_right (fun _ => hphase)
  have image_eq : internal.image addSeam = goodCuts d y := by
    ext c
    constructor
    · rintro hc
      obtain ⟨s,hs,rfl⟩ := mem_image.mp hc
      simpa only [goodCuts, mem_filter, mem_univ, true_and, seam_even, seam_six, strip_add]
        using (mem_filter.mp hs).2
    · intro hc
      obtain ⟨hp,hs,hb⟩ := (mem_filter.mp hc).2
      refine mem_image.mpr ⟨stripSeam c, mem_filter.mpr ⟨mem_univ _, ?_, hb⟩, add_strip _ hp⟩
      exact (seam_six _).mp (by rwa [add_strip _ hp])
  have hinj : Function.Injective (@addSeam n) := Function.LeftInverse.injective strip_add
  rw [count, card_product, ← image_eq, card_image_of_injective _ hinj]
  rfl

end WangEight.Cuts
