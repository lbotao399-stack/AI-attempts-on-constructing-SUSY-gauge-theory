import ActualFirstFrameFlatVelocityCore432
import ActualOldFrameYSmoothFromJoint432

/-! Derivative of the true local physical ordered-frame root, not a
second velocity fit. Any genuine differentiable solution of the actual
completed original frame equation on a straight fine strike has the
same unique derivative, the literal analytic reference DQ velocity.
The next caller supplies the actual same compact Borel IFT branch. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped Matrix BigOperators ContDiff Topology
open Filter
noncomputable section
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable {I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]
local notation "A0"=>ActualFrameInput N.val
local notation "Z"=>FrameVec I

theorem actualFirstPhysicalFrameIFTFlatVelocity432
    (W:ActualFramePairRoutes N.val I J)(C:ActualFrameRouteCertificate W)(A:A0)
    (z:ℝ→Z)(hz0:z 0=0)(hz:DifferentiableAt ℝ z 0)
    (hEq:∀ᶠ t in 𝓝 (0:ℝ),actualFrameY (fun _=>1) W (t • A) (z t)=0):
    HasDerivAt z (actualFirstReferenceFrameVelocity432 N (fun _=>1) W 0 A) 0:=by
  let v:=deriv z 0
  have hv:HasDerivAt z v 0:=hz.hasDerivAt
  let Y:A0×Z→Z:=fun az=>actualFrameY (fun _=>1) W az.1 az.2
  have hY:HasFDerivAt Y (fderiv ℝ Y (0,0)) (0,0):=
    ((actualOldFrameYSmooth432 (fun _=>1) W).differentiable (by simp) (0,0)).hasFDerivAt
  have hA:HasDerivAt (fun t:ℝ=>t • A) A 0:=by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const A
  have hV:HasDerivAt (fun t:ℝ=>t • v) v 0:=by
    simpa using (hasDerivAt_id (0:ℝ)).smul_const v
  have h1:HasDerivAt (fun t:ℝ=>actualFrameY (fun _=>1) W (t • A) (z t))
      (fderiv ℝ Y (0,0) (A,v)) 0:=by
    have hP:=hA.prodMk hv
    have h0:((fun t:ℝ=>(t • A,z t)) 0)=(0,0):=by simp [hz0]
    have hh:HasFDerivAt Y (fderiv ℝ Y (0,0)) ((fun t:ℝ=>(t • A,z t)) 0):=h0 ▸ hY
    exact hh.comp_hasDerivAt 0 hP
  have h2:HasDerivAt (fun t:ℝ=>actualFrameY (fun _=>1) W (t • A) (t • v))
      (fderiv ℝ Y (0,0) (A,v)) 0:=by
    have hP:=hA.prodMk hV
    have h0:((fun t:ℝ=>(t • A,t • v)) 0)=(0,0):=by simp
    have hh:HasFDerivAt Y (fderiv ℝ Y (0,0)) ((fun t:ℝ=>(t • A,t • v)) 0):=h0 ▸ hY
    exact hh.comp_hasDerivAt 0 hP
  have hZero:HasDerivAt (fun t:ℝ=>actualFrameY (fun _=>1) W (t • A) (z t)) 0 0:=
    (hasDerivAt_const (0:ℝ) (0:Z)).congr_of_eventuallyEq (by filter_upwards [hEq] with t ht;exact ht)
  have hSlope:fderiv ℝ Y (0,0) (A,v)=0:=h1.unique hZero
  have hFlat:HasDerivAt (fun t:ℝ=>actualFrameY (fun _=>1) W (t • A) (t • v))
      (frameH0 *ᵥ v+(2:ℝ) • actualFramePairInputMean432 W A) 0:=by
    apply hasDerivAt_pi.mpr
    intro p
    exact actualFrameFlatYEntryTangent432 W C A v p
  have he:frameH0 *ᵥ v+(2:ℝ) • actualFramePairInputMean432 W A=0:=
    (hFlat.unique h2).trans hSlope
  have hh:frameH0 *ᵥ v= -((2:ℝ) • actualFramePairInputMean432 W A):=
    eq_neg_of_add_eq_zero_left he
  have hsol:=congrArg (fun w:Z=>frameH0Inverse *ᵥ w) hh
  rw [Matrix.mulVec_mulVec,frameH0LeftInverse,Matrix.one_mulVec] at hsol
  have hVeq:v=actualFirstReferenceFrameVelocity432 N (fun _=>1) W 0 A:=by
    unfold actualFirstReferenceFrameVelocity432
    rw [actualFrameFlatJacobianEqH0432 W C,actualOldFrameFlatInputLine432 N W C]
    change v=-(frameH0⁻¹*ᵥ((2:ℝ) • actualFramePairInputMean432 W A))
    rw [Matrix.inv_eq_left_inv frameH0LeftInverse]
    simpa [Matrix.mulVec_neg] using hsol
  simpa [←hVeq] using hv

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstPhysicalFrameIFTFlatVelocity432
