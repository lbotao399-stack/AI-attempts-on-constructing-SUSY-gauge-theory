import WilsonPolar
import FinePlus

/-!
# The transported overlap controls the original Dirac operator on all fields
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
open XuGap.OriginalMeasure.Occupied (posChir negChir pos_quat)
open XuGap.ActualMagneticGraphBound XuGap.ActualMagneticGraphClosure
variable {D : ℝ}

omit [NeZero n] in
theorem plus_chir (v : Fields n) :
    plusProjection n v = onFields (posChir n) v := by
  change (((physicalPlus n).orthogonalProjection v):Fields n) = _
  rw [plus_occupied]
  exact onFields_projection _ pos_quat.adjoint pos_quat.sq v

omit [NeZero n] in
theorem reflection_chir (v : Fields n) :
    (physicalPlus n).reflection v = onFields chir v := by
  rw [Submodule.reflection_apply]
  change 2 • plusProjection n v - v = _
  rw [two_smul,plus_chir]
  apply (flatten n).injective
  rw [map_sub,map_add,flatten_onFields,flatten_onFields,posChir,
    XuGap.OriginalMeasure.Occupied.upper,smul_mulVec_assoc,add_mulVec,one_mulVec]
  module

theorem physical_dirac (A : Config n) (v : Fields n) :
    bandDirac (fineOccupied (seam A) 1) v = onFields (magneticOverlap A) v := by
  have e : onFields (fineOccupied (seam A) 1) v - (v - plusProjection n v) =
      onFields (chir * magneticOverlap A) v := by
    rw [plus_chir,fine_blocks,negChir]
    apply (flatten n).injective
    simp only [map_sub,flatten_onFields,add_mulVec,sub_mulVec,one_mulVec]
    abel
  rw [band_action,e,reflection_chir,onFields_mul,←mul_assoc,XuGap.OriginalMeasure.chir_sq,one_mul]

theorem mean_action (A : Config n) (v : Fields n) :
    meanOp A (readField n v) = ∑' z, meanOffset 0 A v z :=
  ((ContinuousLinearMap.apply ℂ (LinkFields n) (readField n v)).hasSum
    (physical_series A)).tsum_eq.symm

def fineCost := (1/32:ℝ)*seriesCost + 2*secondMoment

theorem fine_comparison (h : twistedGauge β A ≠ 0) (a : 0 ≤ δ) (t : loops (seam A) δ)
    (v : Fields n) :
    ‖bandDirac (fineOccupied (seam A) 1) v - word 0 (seam A) (asSite v)‖ ≤
      fineCost * δ * ‖v‖ := by
  have c := polar_estimate h a t
  have p := ((readMatrix n (magneticOverlap A) - meanOp (seam A)).le_opNorm (readField n v)).trans
    (mul_le_mul_of_nonneg_right c (norm_nonneg _))
  rw [ContinuousLinearMap.sub_apply,read_eval,mean_action,(readField n).norm_map] at p
  rw [physical_dirac,←(readField n).norm_map,map_sub]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑' z, meanOffset 0 (seam A) v z) _).trans
    ((add_le_add p (averaged_word a t 0 v)).trans ?_)
  unfold fineCost
  exact le_of_eq (by ring)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.plus_chir
#print axioms XuGap.MagneticGrid.reflection_chir
#print axioms XuGap.MagneticGrid.physical_dirac
#print axioms XuGap.MagneticGrid.mean_action
#print axioms XuGap.MagneticGrid.fine_comparison
