import WilsonCircle

/-!
# Spin and shift order for the two conjugate Wilson factors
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
theorem hop_formula (b : Bool) (p : Fin 4 → ℝ) (i : Fin 4) :
    (∑ d : Bool, mFourier (stepOf (some (i,d))) (pointOf p) • hopping b (some (i,d))) =
      -(Real.cos (p i):ℂ) • (1:SpinMap) +
      ((if b then Complex.I else -Complex.I)*(Real.sin (p i):ℂ)) • gammaCLM i := by
  rw [Fintype.sum_bool,stepOf,stepOf,radial_character,radial_back,hopping,hopping]
  cases b <;> simp only [Bool.false_eq_true,Bool.true_eq_false,ite_false,ite_true] <;> module

theorem hops_on_cube (b : Bool) (p : Fin 4 → ℝ) :
    fourierWilson b (pointOf p) = wilsonPart p b := by
  rw [fourierWilson,Fintype.sum_option,stepOf,mFourier_zero,ContinuousMap.one_apply,one_smul,
    hopping,Fintype.sum_prod_type]
  simp only [hop_formula,sum_add_distrib,←sum_smul,sum_neg_distrib]
  have a : (wilsonW p:ℂ) = 3 - ∑ i, (Real.cos (p i):ℂ) := by
    simp [wilsonW,wilsonT,wilsonZ,sum_sub_distrib]
    ring
  rw [wilsonPart,a,realSlash,smul_sum]
  simp only [smul_smul]
  apply ContinuousLinearMap.ext
  intro u
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.neg_apply,sub_smul,neg_smul,sub_eq_add_neg,add_smul]
  abel

theorem fourier_wilson_cont (b : Bool) : Continuous (fourierWilson b) :=
  continuous_finset_sum _ fun s _ => (mFourier (stepOf s)).continuous.smul continuous_const

theorem hop_length (s : Option Step) : indexLength (stepOf s) ≤ 1 := by
  rcases s with _ | ⟨i,d⟩
  · simp [indexLength,stepOf]
  cases d <;> simp [stepOf,indexLength,stepVector,apply_ite]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.hop_formula
#print axioms XuGap.MagneticGrid.hops_on_cube
#print axioms XuGap.MagneticGrid.fourier_wilson_cont
#print axioms XuGap.MagneticGrid.hop_length
