import SelectedSector.OrientedPair

/-! Choose one orientation per plane. Signed permutations of positive
determinant already identify all six diagonal coefficients. A
reversal in an absent axis compensates any other single reflection. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open Equiv
variable {M : (Fin 4 → Fin 4) → ℝ}

theorem plane_permutation (i j : Fin 4) (h : i ≠ j) :
    ∃ p : Perm (Fin 4), p 0 = i ∧ p 1 = j := by
  let q := Equiv.swap 0 i
  have h₀ : q 0 = i := Equiv.swap_apply_left _ _
  have h₁ : i ≠ q 1 := h₀ ▸ q.injective.ne (by decide : (0:Fin 4) ≠ 1)
  refine ⟨Equiv.swap (q 1) j * q,?_,?_⟩
  · rw [Perm.mul_apply,h₀,Equiv.swap_apply_of_ne_of_ne h₁ h]
  · rw [Perm.mul_apply,Equiv.swap_apply_left]

theorem properMoment.diagonal (h : properMoment M) (w : Fin 4 → Fin 4)
    (hw : w 0 < w 1) (h₀ : w 0 = w 2) (h₁ : w 1 = w 3) :
    M w = M ![0,1,0,1] := by
  obtain ⟨p,hp,hq⟩ := plane_permutation (w 0) (w 1) hw.ne
  let s (i : Fin 4) := if i = 0 then Perm.sign p else 1
  have hs : (∏ i, s i) = Perm.sign p := by simp [s]
  have he : p ∘ ![0,1,0,1] = w := by
    funext i
    fin_cases i <;> simp [hp,hq,h₀,h₁]
  have hr := h p s hs ![0,1,0,1]
  rw [he,Fin.prod_univ_four] at hr
  simpa [s,Int.units_mul_self] using hr

theorem properMoment.unsupported (h : properMoment M) (w : Fin 4 → Fin 4)
    (hw : ¬ Function.Bijective w) (r : Fin 4) :
    M w = ((∏ i, axisFlip r (w i) : ℤˣ) : ℤ) * M w := by
  have hns : ¬ Function.Surjective w :=
    fun hs => hw ((Fintype.bijective_iff_surjective_and_card w).mpr ⟨hs,rfl⟩)
  obtain ⟨t,ht⟩ := not_forall.mp hns
  have h₁ (i : Fin 4) : axisFlip t (w i) = 1 :=
    if_neg (fun he => ht ⟨i,he⟩)
  let s (i : Fin 4) := axisFlip r i * axisFlip t i
  have hs : (∏ i, s i) = Perm.sign (Equiv.refl (Fin 4)) := by
    unfold s
    rw [Finset.prod_mul_distrib,flip_product,flip_product,Int.units_mul_self,Perm.sign_refl]
  simpa [s,h₁,Function.comp_def] using h (Equiv.refl (Fin 4)) s hs w

#print axioms XuGap.SelectedSector.plane_permutation
#print axioms XuGap.SelectedSector.properMoment.diagonal
#print axioms XuGap.SelectedSector.properMoment.unsupported
end XuGap.SelectedSector
