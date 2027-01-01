import ActualOldNativeRawQLocalComplete432
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Topology.Algebra.Module.FiniteDimension
/-! Original actual completed frame equation on the full finite
based-pair matrix bank, not only a one-dimensional insertion curve.
Exact actual Jacobian determinant pays the joint IFT, giving a
smooth local branch and its neighborhood uniqueness. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped Matrix BigOperators ContDiff Topology
open Filter
set_option maxHeartbeats 2500000
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local notation "Z" => FrameVec I
local notation "F" => ActualOldBasedMatrixBank432 I
local notation "Mat" => Matrix (FrameSlot I) (FrameSlot I) ℝ

theorem actualOldNativeBasedJacobianAction432(F0:F)(z v:Z):
    fderiv ℝ (fun zz=>actualOldBasedFrameY432 F0 zz) z v=
      actualOldBasedJacobian432 F0 z *ᵥ v:=by
  let D:=fderiv ℝ (fun zz=>actualOldBasedFrameY432 F0 zz) z
  have he:LinearMap.toMatrix' D.toLinearMap=actualOldBasedJacobian432 F0 z:=by
    ext i j
    rfl
  rw [←he,LinearMap.toMatrix'_mulVec]
  rfl

theorem actualOldNativeJointBasedFrameIFT432(F0:F)(z:Z)
    (hY:actualOldBasedFrameY432 F0 z=0)
    (hH:IsUnit (actualOldBasedJacobian432 F0 z).det):
    ∃ψ:F→Z,ψ F0=z∧ContDiffAt ℝ ⊤ ψ F0∧
      (∀ᶠ F' in nhds F0,actualOldBasedFrameY432 F' (ψ F')=0)∧
      (∀ᶠ p in nhds (F0,z),actualOldBasedFrameY432 p.1 p.2=0↔ψ p.1=p.2):=by
  let H:=actualOldBasedJacobian432 F0 z
  let Y:F×Z→Z:=fun p=>actualOldBasedFrameY432 p.1 p.2
  have hSmooth:ContDiff ℝ ⊤ Y:=actualOldBasedFrameYSmooth432
  let D:=fderiv ℝ Y (F0,z)
  have hD:HasFDerivAt Y D (F0,z):=(hSmooth.differentiable (by simp) (F0,z)).hasFDerivAt
  let R:Z→L[ℝ]F×Z:=ContinuousLinearMap.inr ℝ F Z
  have hR:HasFDerivAt (fun v:Z=>Y (F0,v)) (D∘L R) z:=by
    have hp:HasFDerivAt (fun v:Z=>(F0,v)) R z:=by
      have h1:HasFDerivAt (fun _:Z=>F0) (0:Z→L[ℝ]F) z:=hasFDerivAt_const _ _
      have h2:HasFDerivAt (fun v:Z=>v) (ContinuousLinearMap.id ℝ Z) z:=hasFDerivAt_id _
      exact h1.prodMk h2
    exact hD.comp z hp
  have hRact(v:Z):(D∘L R) v=H*ᵥv:=by
    rw [←hR.fderiv]
    exact actualOldNativeBasedJacobianAction432 F0 z v
  let inv:Z→L[ℝ]Z:=LinearMap.toContinuousLinearMap (H⁻¹).mulVecLin
  have hl:(D∘L R)∘L inv=ContinuousLinearMap.id ℝ Z:=by
    apply ContinuousLinearMap.ext
    intro v
    change (D∘L R) (H⁻¹*ᵥv)=v
    rw [hRact,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv H hH,Matrix.one_mulVec]
  have hr:inv∘L (D∘L R)=ContinuousLinearMap.id ℝ Z:=by
    apply ContinuousLinearMap.ext
    intro v
    change H⁻¹*ᵥ((D∘L R) v)=v
    rw [hRact,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul H hH,Matrix.one_mulVec]
  have hi:(D∘L R).IsInvertible:=ContinuousLinearMap.IsInvertible.of_inverse hl hr
  have hc:ContDiffAt ℝ ⊤ Y (F0,z):=hSmooth.contDiffAt
  let ψ:=hc.implicitFunction (by simp) hi
  have h0:ψ F0=z:=hc.implicitFunction_apply_self (by simp) hi
  have hψ:ContDiffAt ℝ ⊤ ψ F0:=hc.contDiffAt_implicitFunction (by simp) hi
  have hψY:=hc.eventually_apply_implicitFunction (by simp) hi
  have huniq:=hc.eventually_apply_eq_iff_implicitFunction (by simp) hi
  refine ⟨ψ,h0,hψ,?_,?_⟩
  · filter_upwards [hψY] with x hx
    simpa [Y,ψ,hY] using hx
  · filter_upwards [huniq] with p hp
    simpa [Y,ψ,hY] using hp
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeBasedJacobianAction432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeJointBasedFrameIFT432
