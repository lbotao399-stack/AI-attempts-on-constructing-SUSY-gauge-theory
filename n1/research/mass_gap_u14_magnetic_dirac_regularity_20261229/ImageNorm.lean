import Regularity.Absorption

/-!
# Exact norm of the radial Clifford action on trial fields
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)
open Finset

open XuGap.NativeGridCells947 (unitCell unitMeasure unitMeasure_probability)


theorem radial_point_symmetry (a x : Vec) (u v : Fiber) :
    ⟪radial a x u,v⟫_ℝ = ⟪u,radial a x v⟫_ℝ := by
  simp only [radial,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
  apply sum_congr rfl
  intro i _
  rw [show ⟪gammaReal i u,v⟫_ℝ = ⟪u,gammaReal i v⟫_ℝ from real_symmetric i u v]

theorem radial_norm (a x : Vec) (v : Trial) :
    ‖radial a x (atPoint x v)‖^2 = radSq a x * ‖atPoint x v‖^2 := by
  rw [←real_inner_self_eq_norm_sq,radial_point_symmetry,radial_twice,real_inner_smul_right,
    real_inner_self_eq_norm_sq]

theorem image_norm (a x : Vec) (v : Trial) :
    ‖(imageD a v).val x‖^2 = radSq a x * ‖flatD v.val x‖^2 := by
  rw [image_eq,←flat_eval,radial_norm]

#print axioms XuGap.MagneticGrid.Regularity.radial_point_symmetry
#print axioms XuGap.MagneticGrid.Regularity.radial_norm
#print axioms XuGap.MagneticGrid.Regularity.image_norm

end XuGap.MagneticGrid.Regularity
