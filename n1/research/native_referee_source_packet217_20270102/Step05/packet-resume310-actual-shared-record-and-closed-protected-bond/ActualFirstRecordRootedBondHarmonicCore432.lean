import ActualProtectedRecordRootedLinearCore432
import ActualFirstFlatPredictorHarmonic432
import ActualOldOrderedFrameRouteCertificate432
/-! Literal original harmonic specialization, split because earlier
protected record geometry/gradient declarations are already strict.
The theorem body is exact original candidate. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {L J:ℕ}
/-- Same actual flat record also gives the full harmonic constant
response for a straight lift of L units; all frame effects cancel
by identical true offsets. A gradient and harmonic sum can then
be treated by the linearity of the compiled rootedBond formula. -/
theorem actualFirstRecordRootedBondHarmonic432 (hL:0<L)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(c:Fin 4→ℝ):
    actualFirstRecordRootedBondLinear432 D (fun e=>c e.2)=L*c D.axis:=by
  let WL:=actualOrderedFrameTable D.rootL D.lift D.σL
  let WR:=actualOrderedFrameTable D.rootR D.lift D.σR
  let CL:=actualOrderedFrameRouteCertificate D.rootL D.lift D.σL
  let CR:=actualOrderedFrameRouteCertificate D.rootR D.lift D.σR
  let d:LiftVector:=Pi.single D.axis (L:ℤ)
  have hpathL:∀x y o μ,signedNet (WL.pair x y o) μ=D.lift y μ-D.lift x μ:=by
    intro x y o μ
    exact actualOrderedLiftNet o (D.lift y-D.lift x) μ
  have hpathR:∀x y o μ,signedNet (WR.pair x y o) μ=D.lift y μ-D.lift x μ:=hpathL
  have hconn:∀i:ActualFirstVariableOffsetChoice L J,
      signedNet (List.replicate L (.inl D.axis))=d:=by
    intro i
    have hp:List.replicate L (.inl D.axis)=axisRoute D.axis (L:ℤ):=by
      simp [axisRoute]
    rw [hp]
    funext μ
    rw [axisRoute_net]
    simp [d,Pi.single_apply,eq_comm]
  have h:=actualRootedBondHarmonic432 WL.site WR.site WL.pair WR.pair WL.weight WR.weight
    CL.weightNormalized CR.weightNormalized D.lift D.lift hpathL hpathR
    D.r0 D.r0 D.member D.member (fun _=>List.replicate L (.inl D.axis))
    (fun _=>(1:ℝ)/(L:ℝ)^(4*J)) (actualFirstRecordOffsetWeight432 (J:=J) hL)
    d D.rootLift D.rootLift (fun _=>rfl) hconn c
  change actualFirstRecordRootedBondLinear432 D (fun e=>c e.2)=actualHarmonicPair432 c d at h
  simpa [actualHarmonicPair432,d,Pi.single_apply,mul_comm] using h

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstRecordRootedBondHarmonic432
