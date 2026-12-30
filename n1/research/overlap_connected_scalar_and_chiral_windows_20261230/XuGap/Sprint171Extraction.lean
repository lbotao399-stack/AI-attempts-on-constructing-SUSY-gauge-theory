import XuGap.Sprint110Terminal
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Rooted logarithms before and after the deterministic extraction.
All multiplications are on labelled commuting square-zero marks. -/
noncomputable section
open Finset XuGap.Sprint110
namespace XuGap.Sprint171

variable {ι : Type*} [DecidableEq ι]
abbrev Table (ι : Type*) := Finset ι → ℂ

def conv (a b : Table ι) : Table ι :=
  fun S => ∑ U ∈ S.powerset, a U * b (S \ U)

theorem conv_assoc (a b c : Table ι) : conv (conv a b) c = conv a (conv b c) := by
  funext S
  simp only [conv, sum_mul, mul_sum, sum_sigma']
  refine sum_nbij' (fun p => ⟨p.2, p.1 \ p.2⟩) (fun p => ⟨p.1 ∪ p.2, p.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨U,T⟩ h
    simp only [mem_sigma, mem_powerset] at h ⊢
    exact ⟨h.2.trans h.1, sdiff_subset_sdiff h.1 (Subset.refl _)⟩
  · rintro ⟨T,V⟩ h
    simp only [mem_sigma, mem_powerset] at h ⊢
    exact ⟨union_subset h.1 (h.2.trans sdiff_subset), subset_union_left⟩
  · rintro ⟨U,T⟩ h
    simp only [mem_sigma, mem_powerset] at h
    simp only [union_sdiff_of_subset h.2]
  · rintro ⟨T,V⟩ h
    simp only [mem_sigma, mem_powerset] at h
    have he : (T ∪ V) \ T = V := by
      ext x
      simp only [mem_sdiff, mem_union]
      exact ⟨fun hx => hx.1.resolve_left hx.2, fun hx => ⟨Or.inr hx, (mem_sdiff.mp (h.2 hx)).2⟩⟩
    simp only [he]
  · rintro ⟨U,T⟩ h
    simp only [mem_sigma, mem_powerset] at h
    have he : (S \ T) \ (U \ T) = S \ U := by
      ext x
      simp only [mem_sdiff]
      have ht : x ∈ T → x ∈ U := fun hx => h.2 hx
      tauto
    simp only [he, mul_assoc]

theorem jet_unique (f g b : Table ι) (hf : f ∅ = 1) (hb : conv b f = g) :
    jet f g = b := by
  funext S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have h := congrFun hb S
    unfold conv at h
    rw [← sum_erase_add _ _ (mem_powerset.mpr (Subset.refl S)), sdiff_self,
      show (⊥ : Finset ι) = ∅ from rfl, hf, mul_one] at h
    rw [jet_step, ← h, add_comm, add_sub_assoc]
    have ht : ∑ T ∈ S.ssubsets, jet f g T * f (S \ T) =
        ∑ T ∈ S.ssubsets, b T * f (S \ T) := by
      apply sum_congr rfl
      intro T ht
      rw [ih T (mem_ssubsets.mp ht)]
    rw [ht, ssubsets, sub_self, add_zero]

/-- Without the distinguished root the two factors are r and e.
Their root coefficients are dr and w * e, respectively. -/
structure Split (ι : Type*) where
  r : Table ι
  dr : Table ι
  e : Table ι
  w : Table ι
  hr : r ∅ = 1
  he : e ∅ = 1

def Split.full (p : Split ι) := conv p.r p.e
def Split.root (p : Split ι) := conv p.dr p.e + conv (conv p.w p.r) p.e
def Split.terminal (p : Split ι) := jet p.r p.dr

theorem Split.body (p : Split ι) : p.full ∅ = 1 := by
  simp [full, conv, p.hr, p.he]

theorem Split.extract (p : Split ι) : jet p.full p.root = p.terminal + p.w := by
  have hid : conv p.terminal p.r = p.dr := funext (jet_identity p.r p.dr p.hr)
  apply jet_unique _ _ _ p.body
  unfold full root
  rw [← conv_assoc]
  have h : conv (p.terminal + p.w) p.r = p.dr + conv p.w p.r := by
    rw [← hid]
    funext S
    simp only [conv, Pi.add_apply, add_mul, sum_add_distrib]
  rw [h]
  funext S
  simp only [conv, Pi.add_apply, add_mul, sum_add_distrib]

end XuGap.Sprint171

#print axioms XuGap.Sprint171.conv_assoc
#print axioms XuGap.Sprint171.jet_unique
#print axioms XuGap.Sprint171.Split.body
#print axioms XuGap.Sprint171.Split.extract
