import WangSorting.CoreCertificateOrbits

namespace WangSorting.CoreCertificate
open WangSorting.RunProfiles WangSorting.LongRun

private theorem code_append (cap : Nat) (xs ys : List Nat) :
    profileCode cap (xs++ys) = profileCode cap xs + (cap+1)^xs.length * profileCode cap ys := by
  induction xs with
  | nil => simp [profileCode]
  | cons a xs ih => simp only [List.cons_append,profileCode,ih,List.length_cons,pow_succ]; ring

private def moveDigit (base top code : Nat) : Nat := code/base + top*(code%base)

private theorem code_move (cap : Nat) (ls : List Nat) (hc : ∀ a ∈ ls, a ≤ cap) :
    profileCode cap (ls.rotate 1) =
      moveDigit (cap+1) ((cap+1)^(ls.length-1)) (profileCode cap ls) := by
  cases ls with
  | nil => simp [moveDigit,profileCode]
  | cons a ls =>
    have ha : a<cap+1 := by have := hc a (by simp); omega
    simp [List.rotate_cons_succ,code_append,profileCode,moveDigit,
      Nat.add_mul_div_left _ _ (by omega : 0<cap+1),Nat.div_eq_of_lt ha,Nat.mod_eq_of_lt ha]

/-- Compare packed codes under successive cyclic rotations. Each step moves one
base-(cap+1) digit and uses three small natural-number operations. -/
def cheaperRotation (base top initial : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | turns+1, current =>
    let next := moveDigit base top current
    decide (next < initial) || cheaperRotation base top initial turns next

theorem cheaper_sound (cap initial turns : Nat) (ls : List Nat)
    (hc : ∀ a ∈ ls, a ≤ cap)
    (h : cheaperRotation (cap+1) ((cap+1)^(ls.length-1)) initial turns (profileCode cap ls)=true) :
    ∃ j, profileCode cap (ls.rotate j) < initial := by
  induction turns generalizing ls with
  | zero => simp [cheaperRotation] at h
  | succ t ih =>
    simp only [cheaperRotation,← code_move cap ls hc,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨1,h⟩
    · have h' : cheaperRotation (cap+1) ((cap+1)^((ls.rotate 1).length-1)) initial t
          (profileCode cap (ls.rotate 1)) = true := by simpa using h
      obtain ⟨j,hj⟩ := ih (ls.rotate 1) (fun a ha => hc a (by simpa using ha)) h'
      exact ⟨1+j, by simpa only [List.rotate_rotate] using hj⟩

def packedOrbitGood (d cap : Nat) (ls : List Nat) : Bool :=
  let code := profileCode cap ls
  if cheaperRotation (cap+1) ((cap+1)^(ls.length-1)) code ls.length code then true else good d ls

theorem packed_orbit_sound (d cap m : Nat) (ls : List Nat) (hlen : ls.length=m)
    (he : m%2=0) (hcap : ∀ l ∈ ls, 1≤l ∧ l≤cap) (hd : 2*d < ls.sum)
    (table : check (packedOrbitGood d cap) cap [] m = true) : 0 ≤ gap (word true ls) 4 d := by
  generalize hcode : profileCode cap ls = size
  induction size using Nat.strong_induction_on generalizing ls with
  | h size ih =>
    have htested := check_sound (packedOrbitGood d cap) cap ls [] hcap (hlen ▸ table)
    simp only [List.nil_append, packedOrbitGood] at htested
    split at htested
    · rename_i smaller
      obtain ⟨j,hj⟩ := cheaper_sound cap _ _ ls (fun a ha => (hcap a ha).2) smaller
      have h' := ih _ (hj.trans_eq hcode) (ls.rotate j) (by simpa using hlen)
        (fun l hl => hcap l (by simpa using hl)) (by rwa [(ls.rotate_perm j).sum_eq]) rfl
      rwa [word_rotate_gap _ _ _ (hlen ▸ he)] at h'
    · exact good_sound _ _ hd htested

end WangSorting.CoreCertificate
