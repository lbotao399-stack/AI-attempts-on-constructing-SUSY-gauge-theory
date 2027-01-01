import ActualOldFrameYSmoothFromJoint432
import ActualOldFrameVelocityGauge432
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Actual original completed frame equation on the whole
native stored-link input space, not only a fixed t-line.
Exact original matrix H is the completed derivative in frame
variables. The actual protected continuous stationary branch,
when registered, must agree locally with this smooth IFT branch.
No replacement frame or independently fitted inverse. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators ContDiff Topology
open Filter
noncomputable section
set_option autoImplicit false
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable {I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]
local notation "Z" => FrameVec I
local notation "A" => ActualFrameInput N.val
local notation "Mat" => Matrix (FrameSlot I) (FrameSlot I) ℝ

set_option maxHeartbeats 1000000 in
theorem rawTopActualOriginalMultivariateFrameIFT432(U:Config N.val)(W:ActualFramePairRoutes N.val I J)(z:Z)
    (hY:actualFrameY U W 0 z=0)
    (hH:IsUnit (actualFrameJacobian U W 0 z).det):
    ∃ψ:A→Z,ψ 0=z∧ContDiffAt ℝ ⊤ ψ 0∧
      (∀ᶠ a in 𝓝 (0:A),actualFrameY U W a (ψ a)=0)∧
      (∀φ:A→Z,φ 0=z→ContinuousAt φ 0→
        (∀ᶠ a in 𝓝 (0:A),actualFrameY U W a (φ a)=0)→
        φ=ᶠ[𝓝 (0:A)]ψ):=by
  let H:Mat:=actualFrameJacobian U W 0 z
  let F:A×Z→Z:=fun p=>actualFrameY U W p.1 p.2
  have hF:ContDiff ℝ ⊤ F:=actualOldFrameYSmooth432 U W
  let D:=fderiv ℝ F (0,z)
  have hD:HasFDerivAt F D (0,z):=(hF.differentiable (by simp) _).hasFDerivAt
  let R:Z→L[ℝ]A×Z:=ContinuousLinearMap.inr ℝ A Z
  have hR:HasFDerivAt (fun v:Z=>F (0,v)) (D ∘L R) z:=by
    exact hD.comp z R.hasFDerivAt
  have hRact:∀v:Z,(D ∘L R) v=H *ᵥ v:=by
    intro v
    rw [←hR.fderiv]
    exact (actualOldFrameJacobianAction432 U W 0 z v).symm
  let inv:Z→L[ℝ]Z:=LinearMap.toContinuousLinearMap (H⁻¹).mulVecLin
  have hleft:(D ∘L R) ∘L inv=ContinuousLinearMap.id ℝ Z:=by
    apply ContinuousLinearMap.ext
    intro v
    change (D ∘L R) (H⁻¹ *ᵥ v)=v
    rw [hRact,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv H hH,Matrix.one_mulVec]
  have hright:inv ∘L (D ∘L R)=ContinuousLinearMap.id ℝ Z:=by
    apply ContinuousLinearMap.ext
    intro v
    change H⁻¹ *ᵥ ((D ∘L R) v)=v
    rw [hRact,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul H hH,Matrix.one_mulVec]
  have hi:(D ∘L R).IsInvertible:=ContinuousLinearMap.IsInvertible.of_inverse hleft hright
  have hc:ContDiffAt ℝ ⊤ F (0,z):=hF.contDiffAt
  let ψ:=hc.implicitFunction (by simp) hi
  have hp0:ψ 0=z:=hc.implicitFunction_apply_self (by simp) hi
  have hψ:ContDiffAt ℝ ⊤ ψ 0:=hc.contDiffAt_implicitFunction (by simp) hi
  have he:∀ᶠ a in 𝓝 (0:A),F (a,ψ a)=F (0,z):=
    hc.eventually_apply_implicitFunction (by simp) hi
  have hu:∀ᶠ v in 𝓝 ((0:A),z),F v=F (0,z)↔ψ v.1=v.2:=
    hc.eventually_apply_eq_iff_implicitFunction (by simp) hi
  refine ⟨ψ,hp0,hψ,?_,?_⟩
  · filter_upwards [he] with a ha
    simpa [F,hY] using ha
  · intro φ hφ0 hφ hstat
    have hp:ContinuousAt (fun a:A=>(a,φ a)) 0:=continuousAt_id.prodMk hφ
    have ht:Tendsto (fun a:A=>(a,φ a)) (𝓝 0) (𝓝 ((0:A),z)):=by
      simpa [hφ0] using hp.tendsto
    filter_upwards [ht.eventually hu,hstat] with a ha hb
    exact (ha.mp (by simpa [F,hY] using hb)).symm

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.rawTopActualOriginalMultivariateFrameIFT432
