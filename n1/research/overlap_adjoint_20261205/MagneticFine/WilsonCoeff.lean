import WilsonPower

/-!
# Operator Fourier coefficients and multiplication by a single shift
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
variable {F G : Torus → SpinMap} {r : ℝ} (z : Index)

theorem spin_coeff_bound (h : ∀ x, ‖F x‖ ≤ r) : ‖mFourierCoeff F z‖ ≤ r := by
  rw [mFourierCoeff]
  refine (norm_integral_le_of_norm_le_const (C:=r) (Eventually.of_forall (fun x => ?_))).trans ?_
  · exact (norm_smul_le (mFourier (-z) x) (F x)).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (((mFourier (-z)).norm_coe_le_norm x).trans_eq mFourier_norm)).trans (h x))
  simp

theorem spin_coeff_int (c : Continuous F) :
    Integrable (fun x => mFourier (-z) x • F x) :=
  ((mFourier (-z)).continuous.smul c).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem spin_coeff_sub (c : Continuous F) (a : Continuous G) :
    mFourierCoeff (F-G) z = mFourierCoeff F z - mFourierCoeff G z := by
  simp only [mFourierCoeff,Pi.sub_apply,smul_sub]
  exact integral_sub (spin_coeff_int z c) (spin_coeff_int z a)

theorem spin_coeff_smul (d : ℂ) (F : Torus → SpinMap) :
    mFourierCoeff (fun x => d • F x) z = d • mFourierCoeff F z := by
  simp only [mFourierCoeff,smul_comm _ d]
  exact integral_smul _ _

theorem spin_coeff_left (a : Index) (T : SpinMap) (c : Continuous F) :
    mFourierCoeff (fun x => mFourier a x • (T * F x)) z = T * mFourierCoeff F (z-a) := by
  let B := ContinuousLinearMap.mul ℂ SpinMap T
  change (∫ x, mFourier (-z) x • mFourier a x • (T * F x)) =
    B (∫ x, mFourier (-(z-a)) x • F x)
  rw [←B.integral_comp_comm (spin_coeff_int (z-a) c)]
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_smul,map_smul,←mFourier_add,neg_sub,sub_eq_neg_add]
  rfl

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.spin_coeff_bound
#print axioms XuGap.MagneticGrid.spin_coeff_int
#print axioms XuGap.MagneticGrid.spin_coeff_sub
#print axioms XuGap.MagneticGrid.spin_coeff_smul
#print axioms XuGap.MagneticGrid.spin_coeff_left
