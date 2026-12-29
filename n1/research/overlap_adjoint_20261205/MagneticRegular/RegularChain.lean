import RegularInteger

/-!
# Commutation of the transported edge and the covariant derivative with pullback
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace ContDiff FourierTransform BigOperators ComplexConjugate
open MeasureTheory Topology Filter
open XuGap.NativePTransitions947 (Vec Shift shiftVec)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2)
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5000

variable {ε : ℝ} {u f g : Vec → Fiber}
open Matrix
open scoped Matrix.L2OpNorm
open XuGap.NativePTransitions947 (Mat diagonalRotation)
open XuGap.NativeMagneticNeutralLift947 (perturbPhi)
open XuGap.NativeMagneticSmoothPerturb947 (perturbPhi_contDiff_nat)
open XuGap.ActualFiniteSU2OverlapU01 (colorBasis)
open XuGap.NativePTransitions947 (U Omega Omega_cocycle theta diagonalU_zero centralMinus centralMinus_sq)
open XuGap.NativePSU2947 (Omega_SU)
open XuGap.ActualFiniteSU2OverlapU01 (fundamental)
variable {k l : Shift}

theorem pull_parallel_axis (ε t : ℝ) (i j : Fin 4) (f : Vec → Fiber) (x : Vec) :
    parallel ε (colorPull (axisWinding j) f) i (x,t) =
      colorPull (axisWinding j) (fun y => parallel ε f i (y,t)) x := by
  apply fiber_injective (twistRead (axisWinding j) x)
  rw [pull_value,translate_axis,parallel_actual,parallel_actual]
  change fiberAct (twistRead (axisWinding j) x)
      (fiberAct (edgeRead ε t x i) (colorPull (axisWinding j) f (x+t • e i))) =
    fiberAct (edgeRead ε t (x+e j) i) (f (x+e j+t • e i))
  rw [←fiber_mul,←rotation_step,fiber_mul,pull_value,translate_axis,add_right_comm]

theorem pull_parallel (ε t : ℝ) (i : Fin 4) (k : Shift) (f : Vec → Fiber) (x : Vec) :
    parallel ε (colorPull k f) i (x,t) =
      colorPull k (fun y => parallel ε f i (y,t)) x :=
  congrFun (pull_commute (fun g y => parallel ε g i (y,t))
    (fun j v => funext (pull_parallel_axis ε t i j v)) k f) x

theorem pull_covariant (ε : ℝ) (i : Fin 4) (k : Shift) (a : ContDiff ℝ ∞ f) (x : Vec) :
    covariant ε (colorPull k f) i x = fiberAct (twistRead k x)⁻¹
      (covariant ε f i (shiftVec k x)) := by
  let R := (fiberAct (twistRead k x)⁻¹).toContinuousLinearMap.restrictScalars ℝ
  have t := R.hasFDerivAt.comp_hasDerivAt 0 (parallel_derivative ε (regular_two a) i (shiftVec k x))
  have r := parallel_derivative ε (regular_two (regular_pull k a)) i x
  rw [show (fun t => parallel ε (colorPull k f) i (x,t)) =
      R ∘ (fun t => parallel ε f i (shiftVec k x,t)) from
        funext fun t => pull_parallel ε t i k f x] at r
  exact r.unique t

theorem pull_dirac (ε : ℝ) (k : Shift) (a : ContDiff ℝ ∞ f) :
    continuumDirac ε (colorPull k f) = colorPull k (continuumDirac ε f) := by
  funext x
  conv_rhs => rw [colorPull,dirac_sum,map_sum]
  rw [dirac_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pull_covariant ε i k a,←physical_rotation,spin_rotate,physical_rotation]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.pull_parallel_axis
#print axioms XuGap.MagneticGrid.pull_parallel
#print axioms XuGap.MagneticGrid.pull_covariant
#print axioms XuGap.MagneticGrid.pull_dirac
