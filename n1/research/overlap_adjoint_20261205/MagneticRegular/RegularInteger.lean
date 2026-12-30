import RegularPull

/-!
# All integer windings follow from the four lifted generators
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

theorem all_windings (P : Shift → Prop) (z : P 0)
    (a : ∀ k l, P k → P l → P (k+l)) (b : ∀ k, P k → P (-k))
    (t : ∀ i, P (axisWinding i)) (k : Shift) : P k := by
  let H : AddSubgroup Shift :=
    { carrier := {l | P l}
      zero_mem' := z
      add_mem' := fun {i j} => a i j
      neg_mem' := fun {i} => b i }
  have e (i : Fin 4) : Pi.single i (k i) ∈ H := by
    have h := H.zsmul_mem (x:=axisWinding i) (t i) (k i)
    rw [axisWinding,←Pi.single_zsmul,zsmul_eq_mul,Int.cast_id,mul_one] at h
    exact h
  have u := H.sum_mem (t:=Finset.univ) fun i _ => e i
  rwa [Finset.univ_sum_single] at u

theorem pull_axes (a : periodicColor f) (i : Fin 4) : colorPull (axisWinding i) f = f := by
  funext x
  apply fiber_injective (twistRead (axisWinding i) x)
  rw [pull_value,translate_axis,a]

theorem all_periods (a : periodicColor f) (k : Shift) (x : Vec) :
    f (shiftVec k x) = fiberAct (twistRead k x) (f x) := by
  have h : colorPull k f = f := by
    refine all_windings (fun l => colorPull l f = f) (color_pull_zero _) ?_ ?_ (pull_axes a) k
    · intro j l h t
      rw [←color_pull_add,h,t]
    intro j h
    have q := color_pull_add j (-j) f
    rwa [h,add_neg_cancel,color_pull_zero] at q
  rw [←pull_value k f x,h]

theorem pull_commute (T : (Vec → Fiber) → Vec → Fiber)
    (a : ∀ i f, T (colorPull (axisWinding i) f) = colorPull (axisWinding i) (T f))
    (k : Shift) (f : Vec → Fiber) : T (colorPull k f) = colorPull k (T f) := by
  suffices h : ∀ f, T (colorPull k f) = colorPull k (T f) from h f
  refine all_windings (fun l => ∀ f, T (colorPull l f) = colorPull l (T f)) ?_ ?_ ?_ a k
  · intro g
    rw [color_pull_zero,color_pull_zero]
  · intro j l u v g
    rw [←color_pull_add,v,u,color_pull_add]
  intro j u g
  have r := congrArg (colorPull (-j)) (u (colorPull (-j) g))
  rw [color_pull_add,neg_add_cancel,color_pull_zero,color_pull_add,add_neg_cancel,
    color_pull_zero] at r
  exact r.symm

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.all_windings
#print axioms XuGap.MagneticGrid.pull_axes
#print axioms XuGap.MagneticGrid.all_periods
#print axioms XuGap.MagneticGrid.pull_commute
