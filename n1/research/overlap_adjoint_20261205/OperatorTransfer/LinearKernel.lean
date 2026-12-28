import LocalBounds.KernelProduct

/-!
# Arbitrary real-linear changes of the compact transfer test

The two Jacobians coincide by transposing in an orthonormal
basis. This includes simultaneous changes of energy, longitudinal
and transverse widths, with no condition number in the kernel cost.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5200

local notation "LinearChange" => Momentum →ₗ[ℝ] Momentum
local notation "Change" => Momentum ≃L[ℝ] Momentum

theorem change_integral {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : LinearChange) (ha : A.det ≠ 0) (f : Momentum → Y) :
    (∫ k, f (A k)) = |A.det⁻¹| • (∫ k, f k) := by
  have he : MeasurableEmbedding A :=
    (A.equivOfDetNeZero ha).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  rw [← he.integral_map,Measure.map_linearMap_addHaar_eq_smul_addHaar volume ha,
    integral_smul_measure,ENNReal.toReal_ofReal (abs_nonneg _)]

theorem transpose_det (A : LinearChange) : (LinearMap.adjoint A).det = A.det := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  rw [← LinearMap.det_toMatrix b.toBasis,LinearMap.toMatrix_adjoint,
    Matrix.det_conjTranspose,LinearMap.det_toMatrix,star_trivial]

def pullTest (A : Change) (f : CompactTransfer) : CompactTransfer where
  f k := f.f (A k)
  smooth := f.smooth.comp A.contDiff
  compact := f.compact.comp_homeomorph A.toHomeomorph

theorem pull_kernel (A : Change) (f : CompactTransfer) (x : Momentum) :
    let L : LinearChange := A.toLinearEquiv
    inverseKernel (pullTest A f).test (LinearMap.adjoint L x) =
      |L.det⁻¹| • inverseKernel f.test x := by
  intro L
  have ha : L.det ≠ 0 := by
    change LinearMap.det (A.toLinearEquiv : LinearChange) ≠ 0
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero _
  rw [inverse_formula,inverse_formula,← change_integral L ha (fun k => invWave x k * f.f k)]
  apply integral_congr_ae
  filter_upwards with k
  unfold invWave
  rw [LinearMap.adjoint_inner_right]
  rfl

theorem pull_cost (A : Change) (f : CompactTransfer) :
    kernelNorm (pullTest A f) = kernelNorm f := by
  let L : LinearChange := A.toLinearEquiv
  have ha : L.det ≠ 0 := by
    change LinearMap.det (A.toLinearEquiv : LinearChange) ≠ 0
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero _
  have hb : (LinearMap.adjoint L).det ≠ 0 := by rwa [transpose_det]
  apply smul_right_injective ℝ (abs_ne_zero.mpr (inv_ne_zero hb))
  unfold kernelNorm
  dsimp only
  rw [← change_integral _ hb,← integral_smul]
  apply integral_congr_ae
  filter_upwards with x
  rw [pull_kernel,transpose_det,norm_smul,Real.norm_eq_abs,abs_abs,smul_eq_mul]

#print axioms XuGap.EnergyUnits.change_integral
#print axioms XuGap.EnergyUnits.transpose_det
#print axioms XuGap.EnergyUnits.pull_kernel
#print axioms XuGap.EnergyUnits.pull_cost
end EnergyUnits
end XuGap
