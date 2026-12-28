import WilsonPhysical

/-!
# A uniform bound for the physical infinite sign on the same fine lattice
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ComplexConjugate
set_option maxHeartbeats 3000000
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
open XuGap.ActualNativeAxisOrder (orderWord orderWord_displacement orderWord_length AxisOrder)
open XuGap.ActualNativeFinitePath (gridPath)
open XuGap.ActualNativeOrderAverage (avgOrders_const)
open XuGap.ActualFiniteSU2OverlapU01 (advance adjColor chir gammaSpin liftSpin slack polarity)
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix adjoint_inverse)
open Matrix
open scoped Matrix.L2OpNorm
open Module
open XuGap.ActualU1WilsonGapAlgebraU01.WilsonFrame (H H0 inc lap diff)
open XuGap.ActualU1PolarityConvergenceU01 (polarity_series_summable)
variable {β : ℝ}

variable (h : twistedGauge β A ≠ 0)
    (a : 0 ≤ δ) (t : loops (seam A) δ)

def liftedInverse (A : Config n) :=
  readMatrix n (∑' j, (signCoeff j:ℂ) • (slack (fineKernel A 1))^j)

include h in
theorem inverse_series :
    HasSum (fun j => (signCoeff j:ℂ) • liftedSlack (seam A)^j)
      (liftedInverse (seam A)) := by
  have s := (readMatrix n).hasSum
    (polarity_series_summable _ (fine_wilson_bounds h).1).hasSum
  simp only [map_smul,read_power,←physical_slack] at s
  exact s

include h in
theorem numerator_series :
    HasSum (fun j => (signCoeff j:ℂ) • (liftWilson (seam A) true * liftedSlack (seam A)^j))
      (liftWilson (seam A) true * liftedInverse (seam A)) := by
  let B : LinkEnd n →L[ℂ] LinkEnd n := ContinuousLinearMap.compL ℂ
    (LinkFields n) (LinkFields n) (LinkFields n) (liftWilson (seam A) true)
  have s := B.hasSum (inverse_series h)
  simp only [map_smul] at s
  exact s

include h a t in
theorem numerator_estimate :
    ‖liftWilson (seam A) true * liftedInverse (seam A) - liftSymbol (seam A) normSeries‖ ≤
      seriesCost*δ := by
  obtain ⟨u,v⟩ := signed_total a t (physical_contraction h)
  refine (((numerator_series h).sub (lifted_series (seam A))).norm_le_of_bounded u.hasSum ?_).trans v
  intro j
  let x := liftWilson (seam A) true * liftedSlack (seam A)^j
  let y := liftSymbol (seam A) (signedPower j)
  rw [←smul_sub (signCoeff j:ℂ) x y]
  exact (norm_smul_le (signCoeff j:ℂ) (x-y)).trans
    (mul_le_of_le_one_left (norm_nonneg (x-y)) (signCoeff_norm j))

theorem numerator_scaled (A : Config n) :
    readMatrix n (magneticOverlap A) = (1/2:ℂ) •
      (1 + (1/16:ℂ) • (liftWilson (seam A) true * liftedInverse (seam A))) := by
  rw [magneticOverlap,polarity,←mul_assoc,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,
    map_smul,map_add,read_one,map_smul,read_mul,physical_left]
  rfl

def meanOp (A : Config n) :=
  (1/2:ℂ) • ((1:LinkEnd n) + (1/16:ℂ) • liftSymbol A normSeries)

theorem polar_scaled (P Q : LinkEnd n) :
    ‖(1/2:ℂ) • (1+(1/16:ℂ) • P) - (1/2:ℂ) • (1+(1/16:ℂ) • Q)‖ ≤
      (1/32:ℝ) * ‖P-Q‖ := by
  rw [←smul_sub (1/2:ℂ) ((1:LinkEnd n) + (1/16:ℂ) • P) (1+(1/16:ℂ) • Q),
    add_sub_add_left_eq_sub,←smul_sub (1/16:ℂ) P Q,smul_smul]
  refine (norm_smul_le ((1/2:ℂ)*(1/16:ℂ)) (P-Q)).trans ?_
  rw [norm_mul]
  norm_num

include h a t in
theorem polar_estimate :
    ‖readMatrix n (magneticOverlap A) - meanOp (seam A)‖ ≤
      (1/32:ℝ) * (seriesCost*δ) := by
  rw [numerator_scaled]
  exact (polar_scaled _ _).trans (mul_le_mul_of_nonneg_left (numerator_estimate h a t) (by norm_num))

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.inverse_series
#print axioms XuGap.MagneticGrid.numerator_series
#print axioms XuGap.MagneticGrid.numerator_estimate
#print axioms XuGap.MagneticGrid.numerator_scaled
#print axioms XuGap.MagneticGrid.polar_scaled
#print axioms XuGap.MagneticGrid.polar_estimate
