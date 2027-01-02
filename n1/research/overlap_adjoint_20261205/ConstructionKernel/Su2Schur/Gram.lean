import Su2Schur.Kernel
import Su2Joint.Energy
import XuGap.WardGramFactor
import XuGap.WardGramPfaffian

/-! The centered word uses the full Gram determinant. No sum of absolute Wick pairings occurs. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Schur
open XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

open CliffordAlgebra
variable {n l : ℕ}


variable [NeZero l] (A : Op l) (ha : Aᵀ = -A) (hu : IsUnit A)

include ha hu

theorem relative_word {k : ℕ} (f : Fin k → Test (Slot l)) :
    ‖ordered A (blade f)‖ ≤ ‖ordered A 1‖ * ∏ i, (Real.sqrt ‖A⁻¹‖ * len (f i)) := by
  let g : Fin k → Test (Slot l) := fun i => f i ᵥ* A⁻¹
  have he : changeRows (orderedMatrix A) (orderRows g) = orderRows f := by
    rw [← change_ordered]
    simp only [g,Matrix.vecMul_vecMul,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
      Matrix.vecMul_one]
  have h := equation_bound _ (orderRows g) (slot_even l) (skew_order A ha)
  rw [value,he,← on_word,← on_unit] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => Real.sqrt_nonneg _) ?_)
    (norm_nonneg _))
  intro i _
  change Real.sqrt (len (orderRow (f i)) * len (orderRow (g i))) ≤ _
  rw [len_order,len_order]
  have hn := len_nonneg (f i)
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hn)
  rw [Real.sq_sqrt (mul_nonneg hn (len_nonneg _)),mul_pow,Real.sq_sqrt (norm_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (row_unitary_bound A⁻¹ (f i)) hn).trans_eq (by ring)

theorem ordered_unit_ne : ordered A 1 ≠ 0 := by
  have h := pfaffian_square _ (slot_even l) (skew_order A ha)
  rw [order_det,← on_unit] at h
  intro hz
  apply ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  rw [← h,hz]
  norm_num

theorem unit_recursion (u : Test (Slot l)) (p : Bra (Slot l)) :
    ordered A (gen u * p + contractLeft (form A⁻¹ u) p) = 0 := by
  have h := integrate_by_parts A ha (u ᵥ* A⁻¹) p
  rw [Matrix.vecMul_vecMul,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
    Matrix.vecMul_one] at h
  rw [map_add,h]
  exact neg_add_cancel _

omit hu ha [NeZero l] in
theorem centered_cancel {H : Op l} (hh : Hᵀ = -H) (u : Test (Slot l)) (p : Bra (Slot l)) :
    centered n hh (ExteriorAlgebra.map (center l (Slot n))
      (gen u * p + contractLeft (form H u) p)) = 0 := by
  rw [map_add,map_mul,gen,ExteriorAlgebra.map_apply_ι,map_add,centered_step,delete_linear,
    show (center l (Slot n) u).2 = 0 from rfl,gen,map_zero,zero_mul,zero_sub]
  exact neg_add_cancel _

theorem centered_ordered (p : Bra (Slot l)) :
    ordered A 1 • centered n (inverse_skew ha) (ExteriorAlgebra.map (center l (Slot n)) p) =
      ordered A p • (1 : Bra (Slot n)) := by
  refine normal_induction (inverse_skew ha) (fun q =>
    ordered A 1 • centered n (inverse_skew ha) (ExteriorAlgebra.map (center l (Slot n)) q) =
      ordered A q • (1 : Bra (Slot n))) ?_ ?_ ?_ ?_ p
  · dsimp only
    rw [map_one (ExteriorAlgebra.map (center l (Slot n))),centered_one]
  · intro a b h k
    rw [map_add,map_add,smul_add,h,k,map_add,add_smul]
  · intro z a h
    rw [map_smul,map_smul,smul_comm,h,map_smul,smul_eq_mul,mul_smul]
  intro u a _
  rw [centered_cancel,smul_zero,unit_recursion A ha hu,zero_smul]

theorem centered_bound (s : Size (Slot n)) {k : ℕ} (f : Fin k → Test (Slot l)) :
    exterior s (centered n (inverse_skew ha) (selectedNoise (Slot n) f)) ≤
      ∏ i, (Real.sqrt ‖A⁻¹‖ * len (f i)) := by
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (ordered_unit_ne A ha hu))
  rw [← exterior_scale,selectedNoise,centered_ordered A ha hu,exterior_scale]
  exact (mul_le_of_le_one_right (norm_nonneg _) (exterior_one s)).trans (relative_word A ha hu f)

end XuGap.Su2Construction.Schur
end
