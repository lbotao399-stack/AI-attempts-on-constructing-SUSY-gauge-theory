import WilsonSeries

/-!
# Equality of all Fourier coefficients, including the origin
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
open XuGap.ActualNativeBandOperatorMoments (entryCLM entryCLM_apply operator_ext)
open XuGap.ActualNativeBandCoefficient (K)

theorem series_cube (p : Fin 4 → ℝ) :
    normSeries (pointOf p) = (16*(wilsonOmega p:ℂ)⁻¹) • wilsonPart p true := by
  have a := signLayer_summable (pointOf p)
  change HasSum (fun j => (signCoeff j:ℂ) • signedPower j (pointOf p))
    (normSeries (pointOf p)) at a
  simp only [signedPower,hops_on_cube,radial_cube,mul_smul_comm,mul_one,smul_smul,
    Complex.ofReal_pow] at a
  exact a.unique ((scalar_sum p).smul_const (wilsonPart p true))

def fourierOverlap (x : Torus) : SpinMap := (1/2:ℂ) • (1 + (1/16:ℂ) • normSeries x)

theorem fourier_cont : Continuous fourierOverlap :=
  continuous_const.smul (continuous_const.add (continuous_const.smul normSeries_cont))

theorem kernel_entry (i j : Fin 4) (x : Torus) :
    entryCLM i j (fourierOverlap x) = haarEntry 0 i j x := by
  obtain ⟨p,h,rfl⟩ := cube_covers x
  rw [pointOf,haarEntry_real _ _ _ _ h,single_overlap h,entryCLM_apply]
  rw [fourierOverlap,show circleMap (fun i => p i / (2*Real.pi)) = pointOf p from rfl,series_cube,smul_smul]
  rw [show (1/16:ℂ)*(16*(wilsonOmega p:ℂ)⁻¹) = (wilsonOmega p:ℂ)⁻¹ by ring]

theorem kernel_exact (z : Index) : mFourierCoeff fourierOverlap z = KOp 0 z := by
  apply operator_ext
  intro i j
  rw [mFourierCoeff,←(entryCLM i j).integral_comp_comm (spin_coeff_int z fourier_cont),
    entryCLM_apply i j (KOp _ _),KOp_basis_entry,K,mFourierCoeff]
  apply integral_congr_ae
  filter_upwards with x
  rw [map_smul,kernel_entry]

theorem spin_coeff_add {F G : Torus → SpinMap} (z : Index) (c : Continuous F) (a : Continuous G) :
    mFourierCoeff (F+G) z = mFourierCoeff F z + mFourierCoeff G z := by
  simp only [mFourierCoeff,Pi.add_apply,smul_add]
  exact integral_add (spin_coeff_int z c) (spin_coeff_int z a)

theorem coeff_series (z : Index) :
    HasSum (fun j => (signCoeff j:ℂ) • mFourierCoeff (signedPower j) z)
      (mFourierCoeff normSeries z) := by
  simp_rw [←spin_coeff_smul]
  exact hasSum_integral_of_dominated_convergence
    (F:=fun j x => mFourier (-z) x • signLayer j x)
    (f:=fun x => mFourier (-z) x • normSeries x)
    (fun j _ => wilsonSize * (255/256:ℝ)^j)
    (fun j => (spin_coeff_int z (signLayer j).continuous).aestronglyMeasurable)
    (fun j => Eventually.of_forall fun x =>
      (norm_smul_le (mFourier (-z) x) (signLayer j x)).trans
        ((mul_le_of_le_one_left (norm_nonneg _)
          (((mFourier (-z)).norm_coe_le_norm x).trans_eq mFourier_norm)).trans (sign_bound j x)))
    (Eventually.of_forall fun _ => sign_majorant) (integrable_const _)
    (Eventually.of_forall fun x => (signLayer_summable x).const_smul _)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.series_cube
#print axioms XuGap.MagneticGrid.fourier_cont
#print axioms XuGap.MagneticGrid.kernel_entry
#print axioms XuGap.MagneticGrid.kernel_exact
#print axioms XuGap.MagneticGrid.spin_coeff_add
#print axioms XuGap.MagneticGrid.coeff_series
