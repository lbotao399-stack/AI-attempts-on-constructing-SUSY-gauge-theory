import WilsonShift

/-!
# The sign from the reflected second-index gamma cancels the reversed shift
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

def hopRow (b : Bool) (s : Step) : Op n :=
  (-1/2:ℂ) • 1 + (if b = s.2 then (1/2:ℂ) else -1/2) • liftSpin (gammaSpin s.1)

omit [NeZero n] in
theorem read_gamma (i : Fin 4) (v : Fields n) (x : Site n) (j : Fin 3) :
    readFiber (onFields (liftSpin (gammaSpin i)) v x) j =
      gammaCLM i (if i=2 then -readFiber (v x) j else readFiber (v x) j) := by
  rw [readFiber_at,readFiber_at,spin_field,←gamma_frame]
  exact (LinearIsometryEquiv.ofSurjective toSpin spin_surjective).symm_apply_apply _

theorem read_hop (b : Bool) (s : Step) (v : Fields n) (x : Site n) :
    readMatrix n (hopRow b s) (readField n v) (neutralSite n x) =
      spinLift (hopping b (some (turnStep s))) (readFiber (v x)) := by
  rcases s with ⟨i,d⟩
  apply PiLp.ext
  intro j
  rw [hopRow,map_add,map_smul,map_smul,read_one,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,
    read_eval,PiLp.add_apply,PiLp.smul_apply,PiLp.smul_apply,readField_at,readField_at,
    PiLp.add_apply,PiLp.smul_apply,PiLp.smul_apply,read_gamma,spinLift_apply]
  by_cases h : i = 2
  · cases b <;> cases d <;>
      simp [turnStep,XuGap.ActualMagneticSignedPaths.opposite,h,hopping] <;> module
  cases b <;> cases d <;> simp [turnStep,h,hopping]

theorem link_shift (A : Config n) (b : Bool) (s : Step) :
    linkMap A (stepOf (some (turnStep s))) (hopping b (some (turnStep s))) =
      readMatrix n (hopRow b s * orientedShift A s) := by
  apply link_ext
  intro v
  apply PiLp.ext
  intro y
  obtain ⟨x,rfl⟩ := (neutralSite n).surjective y
  rw [stepOf,link_one,read_mul,ContinuousLinearMap.mul_apply,read_eval,read_hop,shift_field]

theorem hop_all (A : Config n) (b : Bool) :
    liftWilson A b = readMatrix n
      ((3:ℂ) • 1 + ∑ s : Step, hopRow b s * orientedShift A s) := by
  rw [liftWilson,Fintype.sum_option,link_onsite,map_add,map_smul,read_one,map_sum]
  refine congrArg ((3:ℂ) • (1:LinkEnd n) + ·) ?_
  let σ : Equiv.Perm Step := Function.Involutive.toPerm turnStep turn_square
  rw [←Equiv.sum_comp σ (fun s => linkMap A (stepOf (some s)) (hopping b (some s)))]
  exact sum_congr rfl fun s _ => link_shift A b s

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.read_gamma
#print axioms XuGap.MagneticGrid.read_hop
#print axioms XuGap.MagneticGrid.link_shift
#print axioms XuGap.MagneticGrid.hop_all
