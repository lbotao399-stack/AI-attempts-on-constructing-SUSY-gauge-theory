import ActualOldNativeRawUniformAngleCap432
import ActualOldNativeRawUniformHessian432
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairCompactAngle851 XuGap.ActualFrameRowMinimizer851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix Matrix.Norms.Operator
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {n:ℕ}[NeZero n]
def actualOldNativeUniformLogBound432(ε:ℝ):ℝ:=(Real.pi/2)*(Real.pi/2+2)*(12*ε)
theorem actualOldNativeUniformLogBoundNonneg432(ε:ℝ)(hε:0≤ε):
    0≤actualOldNativeUniformLogBound432 ε:=by unfold actualOldNativeUniformLogBound432; positivity

theorem actualOldNativeUniformStationaryFromRooted432(U:Config n)(r:Site n)
    (lift:I→LiftVector)(σ:FrameOrder)(ε:ℝ)(hε:0≤ε)(hsmall:3*ε<1)
    (hBsmall:actualOldNativeUniformLogBound432 ε<Real.pi)(r0:I)
    (rev:FrameOrder≃FrameOrder)
    (hRev:∀i j o,actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ) j i (rev o)=
      (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ) i j o)⁻¹)
    (hSelf:∀i o,actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ) i i o=1)
    (hW:∀i j o,chord (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ) i j o)≤ε)
    (h:I→SU2)(hr:h r0=1)
    (hmin:∀q:I→SU2,totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
       (fun _=>1/24) h≤totalCost (actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ))
       (fun _=>1/24) q):
    ∃c:SU2,∃z:FrameVec I,
      (∀i,actualFrameExpGroup (fun d=>z (i,d))=c*h i)∧
      (∀p:FrameSlot I,|z p|≤actualOldNativeUniformLogBound432 ε)∧
      actualFrameY U (actualOrderedFrameTable r lift σ) 0 z=0:=by
  let W:=actualOldOrderedCompactBasedPair432 U (actualOrderedFrameTable r lift σ)
  obtain ⟨c,hangle⟩:=actualOldCompactMeanAngleMinExists432 h
  have hw:∀o:FrameOrder,0≤(1/24:ℝ):=fun _=>by norm_num
  have hs:(∑o:FrameOrder,(1/24:ℝ))=1:=by norm_num [FrameOrder,Fintype.card_perm]
  have hbound:=actualOldNativeRootedMinUniformAngle432 W (fun _=>1/24) hw hs rev hRev (fun _=>rfl) hSelf
    h hmin r0 hr ε hε hsmall hW c hangle
  let f:=fun i:I=>c*h i
  have hfangle:∀i,angle (f i)≤actualOldNativeUniformLogBound432 ε:=hbound
  have hfsmall:∀i,chord (f i)<2:=fun i=>actualOldCompactChordLtTwoFromAngle432 _
    ((hfangle i).trans_lt hBsmall)
  let z:FrameVec I:=fun p=>actualOldCompactLogVector432 (f p.1) p.2
  have hexp:∀i,actualFrameExpGroup (fun d=>z (i,d))=f i:=fun i=>
    actualOldCompactLogExp432 (f i) (hfsmall i)
  have hz:∀d:Fin 3,∑i:I,z (i,d)=0:=fun d=>
    actualOldCompactMeanAngleZero432 h c hangle hfsmall d
  have hzmin:∀h':I→SU2,totalCost W (fun _=>1/24)
      (fun i=>actualFrameExpGroup (fun d=>z (i,d)))≤totalCost W (fun _=>1/24) h':=by
    intro h'
    rw [show (fun i=>actualFrameExpGroup (fun d=>z (i,d)))=f from funext hexp]
    exact (actualOldCompactCostCommonLeft432 W (fun _=>1/24) h c).le.trans (hmin h')
  refine ⟨c,z,hexp,fun p=>(actualOldCompactLogCoordLeAngle432 (f p.1) (hfsmall p.1) p.2).trans (hfangle p.1),?_⟩
  exact actualOldCompactMinStationaryFromLogs432 U r lift σ z hzmin hz
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeUniformStationaryFromRooted432
