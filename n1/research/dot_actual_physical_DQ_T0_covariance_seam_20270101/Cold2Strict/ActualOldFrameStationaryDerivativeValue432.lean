import ActualOldFrameYSmoothFromJoint432
import ActualOldFrameVelocityGauge432
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The actual derivative of a differentiable stationary frame
branch along the literal stored-link direction equals the original
reference velocity. No approximate velocity or matrix inverse
choice, and no differentiation of selection masks. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators ContDiff Topology
open Filter
noncomputable section
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable {I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]
local notation "A" => ActualFrameInput N.val
local notation "Z" => FrameVec I
local notation "Mat" => Matrix (FrameSlot I) (FrameSlot I) ℝ

set_option maxHeartbeats 350000 in
theorem actualOldFrameStationaryDerivativeValue432(U:Config N.val)(W:ActualFramePairRoutes N.val I J)
    (z:Z)(b:A)(ψ:ℝ→Z)(v:Z)(hψ0:ψ 0=z)(hψ:HasDerivAt ψ v 0)
    (hstat:∀ᶠ t in 𝓝 (0:ℝ),actualFrameY U W (t • b) (ψ t)=0)
    (hH:IsUnit (actualFrameJacobian U W 0 z).det):
    v=actualFirstReferenceFrameVelocity432 N U W z b:=by
  let H:Mat:=actualFrameJacobian U W 0 z
  let F:A×Z→Z:=fun p=>actualFrameY U W p.1 p.2
  let D:=fderiv ℝ F (0,z)
  have hD:HasFDerivAt F D (0,z):=
    ((actualOldFrameYSmooth432 U W).differentiable (by simp) _).hasFDerivAt
  have hb:HasDerivAt (fun t:ℝ=>t • b) b 0:=by
    simpa using (hasDerivAt_id (𝕜:=ℝ) 0).smul_const b
  have hpath:HasDerivAt (fun t:ℝ=>(t • b,ψ t)) (b,v) 0:=hb.prodMk hψ
  have hpath0:(fun t:ℝ=>(t • b,ψ t)) 0=(0,z):=by simp [hψ0]
  have hC:HasDerivAt (fun t:ℝ=>F (t • b,ψ t)) (D (b,v)) 0:=
    hD.comp_hasDerivAt_of_eq 0 hpath hpath0.symm
  have hzero:HasDerivAt (fun _:ℝ=>(0:Z)) (D (b,v)) 0:=
    hC.congr_of_eventuallyEq (hstat.mono (fun t ht=>ht.symm))
  have hDv:D (b,v)=0:=by
    simpa using hzero.deriv.symm
  let R:Z→L[ℝ]A×Z:=ContinuousLinearMap.inr ℝ A Z
  have hR:HasFDerivAt (fun u:Z=>F (0,u)) (D ∘L R) z:=hD.comp z R.hasFDerivAt
  have hRact:D (0,v)=H *ᵥ v:=by
    change (D ∘L R) v=_
    rw [←hR.fderiv]
    exact (actualOldFrameJacobianAction432 U W 0 z v).symm
  have hP:HasDerivAt (fun t:ℝ=>(t • b,z)) (b,0) 0:=hb.prodMk (hasDerivAt_const 0 z)
  have hP0:(fun t:ℝ=>(t • b,z)) 0=(0,z):=by simp
  have hL:HasDerivAt (fun t:ℝ=>F (t • b,z)) (D (b,0)) 0:=
    hD.comp_hasDerivAt_of_eq 0 hP hP0.symm
  have hLact:D (b,0)=fderiv ℝ (fun t:ℝ=>actualFrameY U W (t • b) z) 0 1:=by
    exact hL.deriv.symm
  have hsum:D (b,v)=D (b,0)+D (0,v):=by
    rw [←map_add]
    simp
  have hEq:H *ᵥ v=-(D (b,0)):=by
    rw [←hRact]
    exact eq_neg_of_add_eq_zero_left (by simpa [add_comm] using hsum.symm.trans hDv)
  calc
    v=H⁻¹ *ᵥ (H *ᵥ v):=by rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul H hH,Matrix.one_mulVec]
    _=-(H⁻¹ *ᵥ (D (b,0))):=by rw [hEq,Matrix.mulVec_neg]
    _=actualFirstReferenceFrameVelocity432 N U W z b:=by rw [hLact]; rfl
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldFrameStationaryDerivativeValue432
