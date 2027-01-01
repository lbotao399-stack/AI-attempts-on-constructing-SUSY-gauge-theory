import ActualOldFrameAmbientJacobian432
import ActualOldFrameFlatVelocity432
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Actual frame inverse and implicit velocity smooth on the
genuine nonsingular ambient Y branch. Literal physical B7
velocity reentry from same exact partial. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped Matrix BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]{I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]
local notation "A"=>ActualFrameInput n
local notation "Z"=>FrameVec I
local notation "F"=>ActualOldFrameAmbient432 n
local notation "E"=>F×(A×Z)
local notation "Mat"=>Matrix (FrameSlot I) (FrameSlot I) ℝ

theorem actualOldAmbientJacobianDetSmooth432(W:ActualFramePairRoutes n I J):
    ContDiff ℝ ⊤ (fun az:E=>(actualOldAmbientJacobian432 az.1 W az.2.1 az.2.2).det):=by
  simp_rw [Matrix.det_apply']
  apply ContDiff.sum
  intro σ _
  apply ContDiff.mul contDiff_const
  apply contDiff_prod
  intro i _
  exact actualOldAmbientJacobianEntrySmooth432 W _ _

theorem actualOldAmbientJacobianAdjugateEntrySmooth432(W:ActualFramePairRoutes n I J)(i j:FrameSlot I):
    ContDiff ℝ ⊤ (fun az:E=>(actualOldAmbientJacobian432 az.1 W az.2.1 az.2.2).adjugate i j):=by
  simp_rw [Matrix.adjugate_apply,Matrix.det_apply']
  apply ContDiff.sum
  intro σ _
  apply ContDiff.mul contDiff_const
  apply contDiff_prod
  intro k _
  by_cases h:σ k=j
  · simp only [Matrix.updateRow_apply,h,if_true]
    exact contDiff_const
  · simpa [Matrix.updateRow_apply,h] using actualOldAmbientJacobianEntrySmooth432 W (σ k) k

theorem actualOldAmbientJacobianInverseEntrySmooth432(W:ActualFramePairRoutes n I J)(az0:E)(i j:FrameSlot I)
    (h:(actualOldAmbientJacobian432 az0.1 W az0.2.1 az0.2.2).det≠0):
    ContDiffAt ℝ ⊤ (fun az:E=>(actualOldAmbientJacobian432 az.1 W az.2.1 az.2.2)⁻¹ i j) az0:=by
  let H:=fun az:E=>actualOldAmbientJacobian432 az.1 W az.2.1 az.2.2
  have hd:ContDiff ℝ ⊤ (fun az:E=>(H az).det):=actualOldAmbientJacobianDetSmooth432 W
  have ha:ContDiff ℝ ⊤ (fun az:E=>(H az).adjugate i j):=actualOldAmbientJacobianAdjugateEntrySmooth432 W i j
  have hs:ContDiffAt ℝ ⊤ (fun az:E=>(H az).det⁻¹*(H az).adjugate i j) az0:=
    (hd.contDiffAt.inv h).mul ha.contDiffAt
  apply hs.congr_of_eventuallyEq
  have hn:∀ᶠ az in nhds az0,(H az).det≠0:=hd.continuous.continuousAt.eventually_ne h
  filter_upwards [hn] with az hz
  have hu:IsUnit (H az).det:=isUnit_iff_ne_zero.mpr hz
  rw [Matrix.nonsing_inv_apply (H az) hu]
  simp

def actualOldAmbientVelocity432(F0:F)(W:ActualFramePairRoutes n I J)(z:Z)(b:A):Z:=
  -((actualOldAmbientJacobian432 F0 W 0 z)⁻¹ *ᵥ actualOldAmbientInputSlope432 F0 W 0 z b)

theorem actualOldAmbientVelocityPhysical432(N:ℕ+)(U:Config N.val)
    [NeZero N.val](W:ActualFramePairRoutes N.val I J)(z:FrameVec I)(b:ActualFrameInput N.val):
    actualOldAmbientVelocity432 (actualOldFrameAmbientPhysical432 U) W z b=
      actualFirstReferenceFrameVelocity432 N U W z b:=by
  unfold actualOldAmbientVelocity432 actualFirstReferenceFrameVelocity432
  rw [actualOldAmbientJacobianPhysical432,actualOldAmbientInputSlopePhysical432]
  have h:HasDerivAt (fun t:ℝ=>t • b) b 0:=by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const b
  have hs:ContDiff ℝ ⊤ (fun az:ActualFrameInput N.val×FrameVec I=>actualFrameY U W az.1 az.2):=
    actualOldFrameYSmooth432 U W
  have hm:ContDiff ℝ ⊤ (fun a:ActualFrameInput N.val=>(a,z)):=by fun_prop
  have hd:DifferentiableAt ℝ (fun a:ActualFrameInput N.val=>actualFrameY U W a z) 0:=
    ((hs.comp hm).differentiable (by simp)) 0
  have hline:=hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 h (by simp)
  have hline':HasDerivAt (fun t:ℝ=>actualFrameY U W (t • b) z)
      (fderiv ℝ (fun a:ActualFrameInput N.val=>actualFrameY U W a z) 0 b) 0:=hline
  rw [fderiv_apply_one_eq_deriv,hline'.deriv]

theorem actualOldAmbientVelocityEntrySmooth432(W:ActualFramePairRoutes n I J)(F0:F)(z:Z)(b:A)(i:FrameSlot I)
    (h:(actualOldAmbientJacobian432 F0 W 0 z).det≠0):
    ContDiffAt ℝ ⊤ (fun fz:F×Z=>actualOldAmbientVelocity432 fz.1 W fz.2 b i) (F0,z):=by
  let P:F×Z→E:=fun fz=>(fz.1,((0:A),fz.2))
  have hp:ContDiff ℝ ⊤ P:=by fun_prop
  unfold actualOldAmbientVelocity432
  simp only [Pi.neg_apply,Matrix.mulVec,dotProduct]
  apply ContDiffAt.neg
  apply ContDiffAt.sum
  intro j _
  have hi:ContDiffAt ℝ ⊤ (fun az:E=>(actualOldAmbientJacobian432 az.1 W az.2.1 az.2.2)⁻¹ i j)
      (P (F0,z)):=actualOldAmbientJacobianInverseEntrySmooth432 W _ i j h
  have hs:ContDiff ℝ ⊤ (fun az:E=>actualOldAmbientInputSlope432 az.1 W az.2.1 az.2.2 b j):=
    contDiff_pi.mp (actualOldAmbientInputSlopeSmooth432 W b) j
  exact (hi.comp (F0,z) hp.contDiffAt).mul ((hs.comp hp).contDiffAt)

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldAmbientVelocityPhysical432
#print axioms Step17Source.Occupied.HardTwo.actualOldAmbientVelocityEntrySmooth432
