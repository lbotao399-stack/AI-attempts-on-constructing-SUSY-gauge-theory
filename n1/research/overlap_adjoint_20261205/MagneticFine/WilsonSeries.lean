import WilsonSupport

/-!
# Uniformly summable numerator with the microscopic sign coefficients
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
def signLayer (j : ℕ) : C(Torus,SpinMap) :=
  ⟨fun x => (signCoeff j:ℂ) • signedPower j x,continuous_const.smul (signed_cont j)⟩

def wilsonSize := ‖(⟨fourierWilson true,fourier_wilson_cont true⟩ : C(Torus,SpinMap))‖

theorem wilson_nonneg : 0 ≤ wilsonSize := norm_nonneg (⟨fourierWilson true,fourier_wilson_cont true⟩ : C(Torus,SpinMap))

theorem signed_decay (j : ℕ) (x : Torus) :
    ‖signedPower j x‖ ≤ wilsonSize * (255/256:ℝ)^j :=
  (norm_mul_le _ _).trans (mul_le_mul
    ((⟨fourierWilson true,fourier_wilson_cont true⟩ : C(Torus,SpinMap)).norm_coe_le_norm x)
    (radial_decay _ _) (norm_nonneg _) wilson_nonneg)

theorem signCoeff_norm (j : ℕ) : ‖(signCoeff j:ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real]
  exact c_norm j

theorem sign_bound (j : ℕ) (x : Torus) : ‖signLayer j x‖ ≤ wilsonSize * (255/256:ℝ)^j :=
  (norm_smul_le (signCoeff j:ℂ) (signedPower j x)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (signCoeff_norm j)).trans (signed_decay j x))

theorem sign_majorant : Summable (fun j : ℕ => wilsonSize * (255/256:ℝ)^j) :=
  (summable_geometric_of_lt_one (by norm_num : 0 ≤ (255/256:ℝ)) (by norm_num)).mul_left wilsonSize

def normSeries (x : Torus) := ∑' j, signLayer j x

theorem signLayer_summable (x : Torus) : HasSum (fun j => signLayer j x) (normSeries x) :=
  (sign_majorant.of_norm_bounded _ fun j => sign_bound j x).hasSum

theorem normSeries_cont : Continuous normSeries :=
  continuous_tsum (fun j => (signLayer j).continuous) sign_majorant sign_bound

theorem scalar_sum (p : Fin 4 → ℝ) :
    HasSum (fun j : ℕ => (signCoeff j:ℂ) * (damping p:ℂ)^j)
      (16*(wilsonOmega p:ℂ)⁻¹) := by
  have h := (damped p).1
  have a : damping p < 1 := (damped p).2.trans_lt (by norm_num)
  have e := XuGap.ActualU1PolaritySpectralU01.scalar_sign_eval _ h a
  have b : 0 < wilsonOmega p := zero_lt_one.trans_le (wilsonOmega_ge_one p)
  rw [if_pos b] at e
  have d : XuGap.ActualU1SignScalarU01.bin (damping p) = 16*(wilsonOmega p)⁻¹ := by
    rw [←div_eq_mul_inv,eq_div_iff b.ne']
    unfold damping
    linarith only [e]
  have s : HasSum (fun j => signCoeff j * damping p ^ j) (XuGap.ActualU1SignScalarU01.bin (damping p)) :=
    (bin_summable _ (by rwa [Real.norm_eq_abs,abs_of_nonneg h])).of_norm.hasSum
  rw [d] at s
  simpa only [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_ofNat]
    using Complex.hasSum_ofReal.mpr s

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.wilson_nonneg
#print axioms XuGap.MagneticGrid.signed_decay
#print axioms XuGap.MagneticGrid.signCoeff_norm
#print axioms XuGap.MagneticGrid.sign_bound
#print axioms XuGap.MagneticGrid.sign_majorant
#print axioms XuGap.MagneticGrid.signLayer_summable
#print axioms XuGap.MagneticGrid.normSeries_cont
#print axioms XuGap.MagneticGrid.scalar_sum
