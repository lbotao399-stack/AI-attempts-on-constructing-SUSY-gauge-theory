import LocalBounds.KernelProduct
import XuGap.SpatialBox

/-!
# Exact spatial plateaux inside a four-dimensional transfer test

The factor -2π comes from offsetRead. This fixes the sign of the dual
map, including for boxes in a boosted spatial plane.
-/
noncomputable section
open MeasureTheory Set Topology Filter Real
open scoped InnerProductSpace ENNReal ComplexConjugate SchwartzMap FourierTransform
namespace XuGap
open Compose
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4700

variable {L : Spatial →L[ℝ] Spacetime} {d : Fin 3 → ℝ}

def Compose.spatialLift (L : Spatial →L[ℝ] Spacetime) : Spatial →L[ℝ] Momentum :=
  coordinates.symm.toContinuousLinearMap.comp L

def Compose.testShift (L : Spatial →L[ℝ] Spacetime) : Spatial →L[ℝ] Momentum :=
  (-(2*π))⁻¹ • spatialLift L

def Compose.boxCovers (L : Spatial →L[ℝ] Spacetime) (d : Fin 3 → ℝ)
    (p : Spatial) (f : CompactTransfer) : Prop :=
  ∀ k, f.f k ≠ 0 → ∀ i, |(spatialLift L).adjoint k i - p i| ≤ d i

theorem Compose.test_shift (L : Spatial →L[ℝ] Spacetime) (y : Spatial) :
    coordinates ((-(2*π)) • testShift L y) = L y := by
  rw [testShift,ContinuousLinearMap.smul_apply,smul_smul,
    mul_inv_cancel₀ (neg_ne_zero.mpr (by positivity) : -(2*π) ≠ 0),one_smul]
  exact coordinates.apply_symm_apply _

theorem Compose.shift_wave (L : Spatial →L[ℝ] Spacetime) (k : Momentum) (y : Spatial) :
    invWave (-(testShift L y)) k = spatialPhase ((spatialLift L).adjoint k) y := by
  rw [invWave,spatialPhase,ContinuousLinearMap.adjoint_inner_right,
    testShift,ContinuousLinearMap.smul_apply,inner_neg_right,real_inner_smul_right,
    real_inner_comm k (spatialLift L y)]
  have hh : 2*π * -((-(2*π))⁻¹ * ⟪k,spatialLift L y⟫_ℝ) = ⟪k,spatialLift L y⟫_ℝ := by
    field_simp [Real.pi_ne_zero]
  rw [hh]

theorem Compose.covered_inverse (hd : ∀ i, 0 < d i) {p : Spatial} {f : CompactTransfer}
    (cover : boxCovers L d p f) (x : Momentum) :
    (∫ y, boxKernel spatialKernel d p y * inverseKernel f.test (x-testShift L y)) =
      inverseKernel f.test x := by
  let K := boxKernel spatialKernel d p
  let Q (y : Spatial) (k : Momentum) := K y * (invWave (x-testShift L y) k * f.f k)
  have cont : Continuous (Function.uncurry Q) := by
    have cf : Continuous f.f := f.smooth.continuous
    have ck : Continuous K := boxKernel_cont _ _ _
    unfold Function.uncurry Q invWave
    fun_prop
  have hi : Integrable (Function.uncurry Q) (volume.prod volume) := by
    refine (((boxKernel_integrable spatialKernel hd p).1).norm.mul_prod f.test.integrable.norm).mono'
      cont.aestronglyMeasurable ?_
    filter_upwards with z
    change ‖K z.1 * (invWave (x-testShift L z.1) z.2 * f.f z.2)‖ ≤ ‖K z.1‖ * ‖f.f z.2‖
    rw [norm_mul,norm_mul,inv_wave_norm,one_mul]
  have iy (y) : boxKernel spatialKernel d p y * inverseKernel f.test (x-testShift L y) =
      ∫ k, Q y k := by
    rw [inverse_formula,← integral_const_mul]
  simp_rw [iy]
  rw [inverse_formula,integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with k
  have factor (y) : Q y k = (boxKernel spatialKernel d p y *
      spatialPhase ((spatialLift L).adjoint k) y) * (invWave x k * f.f k) := by
    unfold Q K
    rw [inv_wave_sub,shift_wave]
    ring
  simp_rw [factor]
  rw [integral_mul_const,boxKernel_phase hd]
  by_cases hf : f.f k = 0
  · simp [hf]
  rw [boxFrequency_plateau hd (cover k hf),one_mul]

#print axioms XuGap.Compose.test_shift
#print axioms XuGap.Compose.shift_wave
#print axioms XuGap.Compose.covered_inverse
end XuGap
