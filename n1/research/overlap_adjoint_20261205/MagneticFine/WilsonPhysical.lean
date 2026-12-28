import WilsonTurn
import WilsonSum

/-!
# The two transported factors are the physical Wilson block and its adjoint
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

theorem axis_row (A : Config n) (b : Bool) (i : Fin 4) :
    (∑ d : Bool, hopRow b (i,d) * orientedShift A (i,d)) =
      (if b then (magneticFrame A).inc i else star ((magneticFrame A).inc i)) - 1 := by
  rw [Fintype.sum_bool]
  cases b
  · rw [if_neg (by decide : ¬false = true),(magneticFrame A).star_inc]
    simp only [orientedShift,hopRow,Bool.false_eq_true,ite_false,ite_true,
      lap,diff,magneticFrame,add_mul,one_mul,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,mul_sub,
      smul_add,smul_sub]
    module
  rw [if_pos rfl]
  simp only [orientedShift,hopRow,Bool.false_eq_true,Bool.true_eq_false,ite_false,ite_true,
    inc,lap,diff,magneticFrame,add_mul,one_mul,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,mul_sub,
    smul_add,smul_sub]
  module

theorem physical_factor (A : Config n) (b : Bool) :
    liftWilson A b =
      readMatrix n (if b then (magneticFrame A).H0 else star (magneticFrame A).H0) := by
  rw [hop_all,Fintype.sum_prod_type]
  simp_rw [axis_row]
  apply congrArg (readMatrix n)
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin]
  cases b <;> simp only [H0,Bool.false_eq_true,ite_false,ite_true,star_add,star_sum,star_neg,star_one] <;>
    module

theorem physical_slack (A : Config n) :
    liftedSlack A = readMatrix n (slack (fineKernel A 1)) := by
  rw [liftedSlack,physical_factor,physical_factor,if_neg (by decide : ¬false = true),if_pos rfl,
    ←read_mul,←(magneticFrame A).H_square,magnetic_literal,slack,pow_two,map_sub,read_one,map_smul]

theorem physical_contraction (h : twistedGauge β A ≠ 0) :
    ‖liftedSlack (seam A)‖ ≤ 1023/1024 := by
  rw [physical_slack]
  exact (read_norm _).trans (fine_wilson_bounds h).1

theorem physical_left (A : Config n) :
    liftWilson A true = readMatrix n (chir * fineKernel A 1) := by
  rw [physical_factor,if_pos rfl,←magnetic_literal]
  change _ = readMatrix n (chir * (chir * (magneticFrame A).H0))
  rw [←mul_assoc,XuGap.OriginalMeasure.chir_sq,one_mul]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.axis_row
#print axioms XuGap.MagneticGrid.physical_factor
#print axioms XuGap.MagneticGrid.physical_slack
#print axioms XuGap.MagneticGrid.physical_contraction
#print axioms XuGap.MagneticGrid.physical_left
