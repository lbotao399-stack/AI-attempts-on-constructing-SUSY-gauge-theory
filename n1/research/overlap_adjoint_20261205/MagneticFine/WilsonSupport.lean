import WilsonPropagate

/-!
# Explicit supports and exact cardinality of a containing box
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
theorem radial_rec (j : ℕ) : radialPower (j+1) =
    radialPower j - (fun x => (1/256:ℂ) • (fourierWilson false x * signedPower j x)) := by
  funext x
  rw [radialPower,pow_succ',slackSymbol,sub_mul,one_mul,smul_mul_assoc,mul_assoc]
  rfl

theorem radial_support (j : ℕ) : withinRadius (radialPower j) (2*j) := by
  induction j with
  | zero =>
    intro z h
    have e : z ≠ 0 := by intro hz; simp [hz,indexLength] at h
    rw [show radialPower 0 = fun _ => (1:SpinMap) by funext x; rw [radialPower,pow_zero],
      spin_coeff_unit,if_neg e]
  | succ j ih =>
    intro z h
    have s : withinRadius (signedPower j) (2*j+1) :=
      wilson_growth (radial_cont j) ih true
    have t := wilson_growth (signed_cont j) s false
    rw [Nat.mul_succ] at h
    rw [radial_rec,spin_coeff_sub _ (radial_cont _)
      (continuous_const.smul ((fourier_wilson_cont false).mul (signed_cont j))),
      spin_coeff_smul,ih _ (lt_of_le_of_lt (by norm_cast;omega) h),t _ h]
    apply ContinuousLinearMap.ext
    intro v
    simp [ContinuousLinearMap.smul_apply]

theorem signed_support (j : ℕ) : withinRadius (signedPower j) (2*j+1) :=
  wilson_growth (radial_cont _) (radial_support _) true

def freqCube (r : ℕ) := Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(r:ℤ)) (r:ℤ)

theorem cube_card (r : ℕ) : (freqCube r).card = (2*r+1)^4 := by
  simp [freqCube,Fintype.card_piFinset,Int.card_Icc]
  omega

theorem cube_encloses {z : Index} {r : ℕ} (h : indexLength z ≤ r) : z ∈ freqCube r := by
  rw [freqCube,Fintype.mem_piFinset]
  intro i
  have b : |(z i:ℝ)| ≤ (r:ℝ) :=
    (single_le_sum (f:=fun j => |(z j:ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans h
  rw [mem_Icc]
  exact_mod_cast abs_le.mp b

theorem freq_zero {F : Torus → SpinMap} {r : ℕ} (a : withinRadius F r)
    (z : Index) (h : z ∉ freqCube r) : mFourierCoeff F z = 0 :=
  a z (lt_of_not_ge fun e => h (cube_encloses e))

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.radial_rec
#print axioms XuGap.MagneticGrid.radial_support
#print axioms XuGap.MagneticGrid.signed_support
#print axioms XuGap.MagneticGrid.cube_card
#print axioms XuGap.MagneticGrid.cube_encloses
#print axioms XuGap.MagneticGrid.freq_zero
