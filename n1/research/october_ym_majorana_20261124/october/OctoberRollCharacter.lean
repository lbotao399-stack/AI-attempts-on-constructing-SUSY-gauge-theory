-- SPDX-License-Identifier: Apache-2.0
import YM.RG.Patch
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The characteristic function of the actual J-fold October offset. -/
set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.RG YM.Lattice
open scoped BigOperators

/-- An offset readout is the uniform average over its original rolls. -/
theorem roll_readout (P : Patch) (F : P.Points → ℂ) :
    ∑ x, (P.weight x : ℂ) * F x =
      ((Fintype.card P.Rolls : ℂ)⁻¹) * ∑ z : P.Rolls, F (P.addRoll z) := by
  classical
  unfold Patch.weight
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.sum_eq_single (P.addRoll z)]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

/-- Applies to every lattice character, in particular to a Cartan flux on a strip. -/
theorem roll_character (P : Patch) (χ : Cover → ℂ) (h0 : χ 0 = 1)
    (hadd : ∀ u v, χ (u+v) = χ u * χ v) :
    ∑ x : P.Points, (P.weight x : ℂ) * χ x.val =
      (((Fintype.card P.Small : ℂ)⁻¹) * ∑ u : P.Small, χ u.val)^P.J := by
  classical
  rw [roll_readout P (fun x => χ x.val)]
  have hprod (z : P.Rolls) : χ (P.addRoll z).val = ∏ i, χ (z i).val := by
    change χ (∑ i, (z i).val) = _
    induction (Finset.univ : Finset (Fin P.J)) using Finset.induction_on with
    | empty => simp [h0]
    | insert i s hi ih => simp [Finset.sum_insert hi, Finset.prod_insert hi, hadd, ih]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (_ : Fin P.J) (u : P.Small) => χ u.val)]
  simp [Patch.Rolls, mul_pow]

#print axioms roll_readout
#print axioms roll_character
end OctoberRecovery
