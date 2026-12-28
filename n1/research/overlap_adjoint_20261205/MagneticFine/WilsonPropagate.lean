import WilsonCoeff

/-!
# One shell of Fourier support for each Wilson action
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ComplexConjugate
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

open Finset UnitAddTorus MeasureTheory Filter Topology
open XuGap.MagneticSpin947 (Spin gamma)
open XuGap.MagneticGammaHermitian947 (gammaCLM)
open XuGap.NativeSmoothBandRealDenom947 XuGap.NativeSmoothBandAlias947
open XuGap.NativeSmoothBandAliasSum947 (boxProduct)
open XuGap.NativeSmoothBandVector947 XuGap.NativeSmoothBandSpin947
open XuGap.NativeOverlapGradientSymbol947 XuGap.NativeActualSmoothBand947
open XuGap.ActualNativeTorusLift (Torus circleMap)
open XuGap.ActualNativeHaarWeights (Index indexLength)
open XuGap.ActualNativeBandHaar (basisSpin haarEntry haarEntry_real)
open XuGap.ActualNativeBandKernel (KOp KOp_basis_entry)
open XuGap.ActualFiniteSU2OverlapU01 (signCoeff)
open XuGap.ActualU1SignScalarU01
variable {p : Fin 4 → ℝ}
open XuGap.ActualMagneticSignedPaths (Step stepVector)
open XuGap.ActualNativeTorusLift (circleRep circleRep_right)
open XuGap.ActualNativeCenteredReduction (centerReal centerIndex centered_abs)
attribute [local instance] Real.fact_zero_lt_one
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
variable {F : Torus → SpinMap} (z : Index)

theorem spin_coeff_wilson (b : Bool) (c : Continuous F) :
    mFourierCoeff (fun x => fourierWilson b x * F x) z =
      ∑ s : Option Step, hopping b s * mFourierCoeff F (z-stepOf s) := by
  simp only [mFourierCoeff,fourierWilson,sum_mul,smul_mul_assoc,smul_sum]
  rw [integral_finset_sum]
  · apply sum_congr rfl
    intro s _
    exact spin_coeff_left z (stepOf s) (hopping b s) c
  intro s _
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  exact (mFourier (-z)).continuous.smul ((mFourier (stepOf s)).continuous.smul
    (continuous_const.mul c))

theorem spin_coeff_unit :
    mFourierCoeff (fun _ : Torus => (1:SpinMap)) z = if z=0 then 1 else 0 := by
  have t := orthonormal_iff_ite.mp (orthonormal_mFourier (d:=Fin 4)) z 0
  simp only [ContinuousMap.inner_toLp,←mFourier_neg,mFourier_zero,ContinuousMap.one_apply,one_mul] at t
  rw [mFourierCoeff,integral_smul_const]
  rw [t]
  by_cases h : z=0
  · rw [if_pos h,if_pos h]; exact one_smul ℂ _
  rw [if_neg h,if_neg h]
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.smul_apply,zero_smul]; rfl

theorem index_triangle (x y : Index) : indexLength (x+y) ≤ indexLength x + indexLength y := by
  rw [indexLength,indexLength,indexLength,←sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [Pi.add_apply,Int.cast_add]; exact abs_add _ _

def withinRadius (F : Torus → SpinMap) (r : ℕ) :=
  ∀ z, (r:ℝ) < indexLength z → mFourierCoeff F z = 0

theorem wilson_growth {r : ℕ} (c : Continuous F) (u : withinRadius F r) (b : Bool) :
    withinRadius (fun x => fourierWilson b x * F x) (r+1) := by
  intro z h
  rw [spin_coeff_wilson z b c]
  apply sum_eq_zero
  intro s _
  have a := index_triangle (z-stepOf s) (stepOf s)
  rw [sub_add_cancel] at a
  push_cast at h
  rw [u _ (by linarith [hop_length s]),mul_zero]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.spin_coeff_wilson
#print axioms XuGap.MagneticGrid.spin_coeff_unit
#print axioms XuGap.MagneticGrid.index_triangle
#print axioms XuGap.MagneticGrid.wilson_growth
