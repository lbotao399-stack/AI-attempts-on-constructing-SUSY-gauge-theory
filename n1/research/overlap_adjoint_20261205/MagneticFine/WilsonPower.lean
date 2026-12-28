import WilsonHops

/-!
# Geometric decay of the untruncated inverse-square-root layers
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
def slackSymbol (x : Torus) : SpinMap := 1 - (1/256:ℂ) • (fourierWilson false x * fourierWilson true x)
def radialPower (j : ℕ) (x : Torus) : SpinMap := (slackSymbol x)^j
def signedPower (j : ℕ) (x : Torus) : SpinMap := fourierWilson true x * radialPower j x

def damping (p : Fin 4 → ℝ) : ℝ := 1-wilsonOmega p ^2/256

theorem damped (p : Fin 4 → ℝ) :
    0 ≤ damping p ∧ damping p ≤ 255/256 := by
  have h : wilsonS2 p ≤ 4 := by
    unfold wilsonS2
    refine (sum_le_sum (g:=fun _ => (1:ℝ)) (fun i _ => ?_)).trans ?_
    · change Real.sin (p i)^2 ≤ 1
      exact (le_add_of_nonneg_right (sq_nonneg (Real.cos (p i)))).trans_eq (Real.sin_sq_add_cos_sq _)
    norm_num
  have w : wilsonW p ^2 ≤ 49 := by
    obtain ⟨a,b⟩ := wilsonT_bounds p
    unfold wilsonW
    nlinarith
  unfold damping
  constructor
  · rw [omega_square]
    linarith
  nlinarith only [wilsonOmega_ge_one p]

theorem radial_cube (j : ℕ) (p : Fin 4 → ℝ) :
    radialPower j (pointOf p) = ((damping p ^ j:ℝ):ℂ) • (1:SpinMap) := by
  have a : slackSymbol (pointOf p) = (damping p:ℂ) • (1:SpinMap) := by
    rw [slackSymbol,hops_on_cube,hops_on_cube,wilson_times,smul_smul,damping,
      Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_div,Complex.ofReal_ofNat]
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,sub_smul,one_smul]
    rw [one_div,div_eq_inv_mul]
  rw [radialPower,a,smul_pow,one_pow,Complex.ofReal_pow]

theorem radial_cont (j : ℕ) : Continuous (radialPower j) :=
  (continuous_const.sub (continuous_const.smul
    ((fourier_wilson_cont false).mul (fourier_wilson_cont true)))).pow j

theorem signed_cont (j : ℕ) : Continuous (signedPower j) :=
  (fourier_wilson_cont true).mul (radial_cont j)

theorem radial_decay (j : ℕ) (x : Torus) : ‖radialPower j x‖ ≤ (255/256:ℝ)^j := by
  obtain ⟨p,_,rfl⟩ := cube_covers x
  rw [radial_cube]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (damped p).1 j)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact pow_le_pow_left₀ (damped p).1 (damped p).2 j

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.damped
#print axioms XuGap.MagneticGrid.radial_cube
#print axioms XuGap.MagneticGrid.radial_cont
#print axioms XuGap.MagneticGrid.signed_cont
#print axioms XuGap.MagneticGrid.radial_decay
