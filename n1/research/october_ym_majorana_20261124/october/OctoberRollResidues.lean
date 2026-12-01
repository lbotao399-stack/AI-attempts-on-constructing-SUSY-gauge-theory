-- SPDX-License-Identifier: Apache-2.0
import OctoberRollCharacter
import YM.Lattice.Crossing

/-! Exact periodization of the centered October weight on its ratio cell. -/
set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.RG YM.Lattice
open scoped BigOperators

def roll_residue_equiv (P : Patch) : P.Small ≃ Site P.L := by
  let g : Ratio 1 P.L := ⟨P.L, by simp⟩
  exact {
    toFun := fun r => wrap P.L r.val
    invFun := fun x => ⟨lift x, g.half_box P.odd_side x⟩
    left_inv := fun r => Subtype.ext (g.half_lift P.odd_side r.val r.property)
    right_inv := wrap_lift
  }

theorem roll_residue_translation (P : Patch) (F : Site P.L → ℂ) (s : Site P.L) :
    ∑ x : P.Points, (P.weight x : ℂ) * F (wrap P.L x.val + s) =
      ∑ x : P.Points, (P.weight x : ℂ) * F (wrap P.L x.val) := by
  classical
  simp only [roll_readout]
  congr 1
  let k : Fin P.J := ⟨0, by have := P.order_cut; omega⟩
  let change : P.Small ≃ P.Small :=
    ((roll_residue_equiv P).trans (Equiv.addRight s)).trans (roll_residue_equiv P).symm
  let shift : P.Rolls ≃ P.Rolls := Equiv.piCongrRight fun i =>
    if i = k then change else Equiv.refl _
  have effect (z : P.Rolls) (i : Fin P.J) :
      wrap P.L ((shift z i).val) = wrap P.L (z i).val + if i = k then s else 0 := by
    by_cases h : i = k
    · subst i
      simp only [shift, Equiv.piCongrRight_apply, change]
      change (roll_residue_equiv P) ((roll_residue_equiv P).symm _) = _
      simp [roll_residue_equiv]
    · simp [shift, Equiv.piCongrRight_apply, h]
  have translated (z : P.Rolls) :
      wrap P.L (P.addRoll (shift z)).val = wrap P.L (P.addRoll z).val + s := by
    change wrap P.L (∑ i, ((shift z i).val)) = wrap P.L (∑ i, (z i).val) + s
    simp only [map_sum, effect, Finset.sum_add_distrib]
    simp
  simp_rw [← translated]
  exact Equiv.sum_comp shift (fun z => F (wrap P.L (P.addRoll z).val))

theorem roll_residue_uniform (P : Patch) (F : Site P.L → ℂ) :
    ∑ x : P.Points, (P.weight x : ℂ) * F (wrap P.L x.val) =
      ((Fintype.card (Site P.L) : ℂ)⁻¹) * ∑ s, F s := by
  classical
  let A := ∑ x : P.Points, (P.weight x : ℂ) * F (wrap P.L x.val)
  have h (s : Site P.L) : ∑ x : P.Points, (P.weight x : ℂ) * F (wrap P.L x.val+s) = A :=
    roll_residue_translation P F s
  have total : (Fintype.card (Site P.L) : ℂ)*A = ∑ s, F s := by
    calc
      _ = ∑ _ : Site P.L, A := by simp
      _ = ∑ s : Site P.L, ∑ x : P.Points, (P.weight x : ℂ) * F (wrap P.L x.val+s) :=
        Finset.sum_congr rfl fun s _ => (h s).symm
      _ = (∑ x : P.Points, (P.weight x : ℂ)) * ∑ s, F s := by
        rw [Finset.sum_comm, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        exact Equiv.sum_comp (Equiv.addLeft (wrap P.L x.val)) F
      _ = _ := by rw [← Complex.ofReal_sum, P.weight_sum]; simp
  change A = _
  rw [← total, ← mul_assoc, inv_mul_cancel₀, one_mul]
  exact_mod_cast Fintype.card_ne_zero

#print axioms roll_residue_translation
#print axioms roll_residue_uniform
end OctoberRecovery
