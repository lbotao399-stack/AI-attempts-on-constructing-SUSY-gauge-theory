import WilsonRead

/-!
# Uniform cost of left multiplication on the transported symbol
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
open XuGap.ActualFiniteSU2OverlapU01 (Config Site Slot Op)
open XuGap.ActualNativeSpinColorLift
open XuGap.ActualNativeTorusWeight (torusShift torusShift_add torusShift_zero)
open XuGap.ActualNativeOrderedTransport (orderTransport orderTransport_norm orderTransport_zero)
open XuGap.ActualNativePhysicalSignPath (physicalOrderTransport physicalOrderTransport_color)
variable {n : ℕ} [NeZero n] {A : Config n} {δ : ℝ}
variable {F G : Torus → SpinMap} {r : ℕ}
    (a : 0 ≤ δ) (t : loops A δ) (c : Continuous F) (h : withinRadius F r)
def hopCost (b : Bool) := ∑ s : Option Step, ‖hopping b s‖

theorem hop_nonneg (b : Bool) : 0 ≤ hopCost b :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem lift_wilson_bound (A : Config n) (b : Bool) : ‖liftWilson A b‖ ≤ hopCost b :=
  (norm_sum_le _ _).trans (sum_le_sum fun _ _ => link_contraction _ _ _)

include h in
theorem single_finite (A : Config n) (b : Bool) (s : Option Step) :
    Summable (fun z => linkMap A (stepOf s + z) (hopping b s * mFourierCoeff F z)) := by
  apply summable_of_ne_finset_zero (s:=freqCube r)
  intro z e
  rw [freq_zero h _ e,mul_zero,map_zero]

include a t h in
theorem single_cost (b : Bool) (s : Option Step) :
    ‖linkMap A (stepOf s) (hopping b s) * liftSymbol A F -
      ∑' z, linkMap A (stepOf s+z) (hopping b s * mFourierCoeff F z)‖ ≤
        (‖hopping b s‖*(2*δ)) * ∑' z, wordPrice F z := by
  have p := ((lift_series h A).mul_left (linkMap A (stepOf s) (hopping b s))).sub
    (single_finite h A b s).hasSum
  have q : Summable (wordPrice F) := window_finite h
  exact p.norm_le_of_bounded (q.hasSum.mul_left _) fun z => single_concat a t s z b F

include a t c h in
theorem mult_cost (b : Bool) {B : ℝ} (u : (∑' z, wordPrice F z) ≤ B) :
    ‖liftWilson A b * liftSymbol A F - liftSymbol A (fun x => fourierWilson b x * F x)‖ ≤
        hopCost b*(2*δ)*B := by
  rw [lift_left c h,liftWilson,sum_mul,←sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun s _ => single_cost a t h b s).trans ?_)
  rw [←sum_mul,←sum_mul]
  exact mul_le_mul_of_nonneg_left u (mul_nonneg (hop_nonneg b) (by positivity))

include a t in
theorem lift_signed (j : ℕ) :
    ‖liftWilson A true * liftSymbol A (radialPower j) - liftSymbol A (signedPower j)‖ ≤
      hopCost true*(2*δ)*layerPrice j :=
  mult_cost a t (radial_cont j) (radial_support j) true (radial_price j)

theorem lift_radial (A : Config n) (j : ℕ) :
    liftSymbol A (radialPower (j+1)) =
      liftSymbol A (radialPower j) - (1/256:ℂ) •
        liftSymbol A (fun x => fourierWilson false x * signedPower j x) := by
  rw [radial_rec]
  exact lift_difference (radial_cont _) (radial_support _) _
    ((fourier_wilson_cont false).mul (signed_cont _))
    (wilson_growth (signed_cont _) (signed_support _) false) _

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.hop_nonneg
#print axioms XuGap.MagneticGrid.lift_wilson_bound
#print axioms XuGap.MagneticGrid.single_finite
#print axioms XuGap.MagneticGrid.single_cost
#print axioms XuGap.MagneticGrid.mult_cost
#print axioms XuGap.MagneticGrid.lift_signed
#print axioms XuGap.MagneticGrid.lift_radial
