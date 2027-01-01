import ActualOldFrameAllOrderInputReadRebound432
import ActualProtectedRecordCompleteReadCoreRebound432
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! Exact literal B7 ordinary predictor DQ outside complete physical
read support. No numerical zero inference or hard2 raw splitting. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851
open scoped Matrix BigOperators
noncomputable section
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}

theorem actualOldFrameVelocityOutsideReads432(U:Config N.val)
    (r:Site N.val)(lift:I→LiftVector)(σ:FrameOrder)(z:FrameVec I)(A:ActualFrameInput N.val)
    (h:∀e∈actualFrameAllOrderTestReads r lift,∀c,A (e,c)=0):
    actualFirstReferenceFrameVelocity432 N U (actualOrderedFrameTable r lift σ) z A=0:=by
  have hh:(fun t:ℝ=>actualFrameY U (actualOrderedFrameTable r lift σ) (t • A) z)=
      (fun _:ℝ=>actualFrameY U (actualOrderedFrameTable r lift σ) 0 z):=by
    funext t
    apply actualOldOrderedFrameYInputRead432
    intro e he c
    simp [Pi.smul_apply,h e he c]
  unfold actualFirstReferenceFrameVelocity432
  rw [hh]
  simp

theorem actualOldProtectedRootFrameInputRead432(U:Config N.val)
    (r:Site N.val)(lift:I→LiftVector)(σ:FrameOrder)(a b:ActualFrameInput N.val)(z:FrameVec I)(r0 x:I)
    (h:∀e∈actualFrameAllOrderTestReads r lift,∀c,a (e,c)=b (e,c)):
    actualFirstProtectedRootFrameMatrix432 U r lift σ a z r0 x=
      actualFirstProtectedRootFrameMatrix432 U r lift σ b z r0 x:=by
  unfold actualFirstProtectedRootFrameMatrix432
  rw [actualOldFramePathInputRead432 U a b r _]
  intro e he c
  exact h e (Finset.mem_union_left _ (actualAllOrderPreliminaryLinkMem r lift x σ e he)) c

theorem actualOldProtectedRootInverseInputRead432(U:Config N.val)
    (r:Site N.val)(lift:I→LiftVector)(σ:FrameOrder)(a b:ActualFrameInput N.val)(z:FrameVec I)(r0 x:I)
    (h:∀e∈actualFrameAllOrderTestReads r lift,∀c,a (e,c)=b (e,c)):
    actualFirstProtectedRootFrameInverse432 U r lift σ a z r0 x=
      actualFirstProtectedRootFrameInverse432 U r lift σ b z r0 x:=by
  unfold actualFirstProtectedRootFrameInverse432
  rw [actualOldFramePathInputRead432 U a b _ _]
  intro e he c
  rw [actualOldFrameReverseRouteReadList432,List.mem_reverse] at he
  exact h e (Finset.mem_union_left _ (actualAllOrderPreliminaryLinkMem r lift x σ e he)) c

set_option maxHeartbeats 1000000 in
theorem actualOldDirectProtectedCompleteReadZero432(U:Config N.val)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(A:ActualFrameInput N.val)
    (h:∀e∈actualFirstProtectedCompleteMidReads432 D.rootL D.rootR D.lift L J D.axis,∀c,A (e,c)=0):
    deriv (actualOldDirectProtectedGerm432 N U D A) 0=0:=by
  have hL:∀e∈actualFrameAllOrderTestReads D.rootL D.lift,∀c,A (e,c)=0:=
    fun e he c=> h e (Finset.mem_union_left _ (Finset.mem_union_left _ he)) c
  have hR:∀e∈actualFrameAllOrderTestReads D.rootR D.lift,∀c,A (e,c)=0:=
    fun e he c=> h e (Finset.mem_union_left _ (Finset.mem_union_right _ he)) c
  have hvL:=actualOldFrameVelocityOutsideReads432 N U D.rootL D.lift D.σL D.zL A hL
  have hvR:=actualOldFrameVelocityOutsideReads432 N U D.rootR D.lift D.σR D.zR A hR
  have hh:actualOldDirectProtectedGerm432 N U D A=
     (fun _:ℝ=>actualFirstProtectedNormalizedMean432
       (actualFirstProtectedConnectorMean432 U D.rootL D.rootR D.lift D.σL D.σR
         0 D.zL D.zR D.r0 L J D.axis D.member)):=by
    funext t
    unfold actualOldDirectProtectedGerm432
    dsimp only
    rw [hvL,hvR]
    simp only [smul_zero,add_zero]
    apply congrArg actualFirstProtectedNormalizedMean432
    unfold actualFirstProtectedConnectorMean432
    apply congrArg (fun Q:Mat2=>(1/(L:ℂ)^(4*J)) • Q)
    apply Finset.sum_congr rfl
    intro d _
    rw [actualOldProtectedRootFrameInputRead432 N U D.rootL D.lift D.σL (t • A) 0 D.zL D.r0 (D.member d)
        (fun e he c=>by simp [Pi.smul_apply,hL e he c]),
      actualOldProtectedRootInverseInputRead432 N U D.rootR D.lift D.σR (t • A) 0 D.zR D.r0 (D.member d)
        (fun e he c=>by simp [Pi.smul_apply,hR e he c])]
    rw [actualOldFramePathInputRead432 U (t • A) 0 _ _]
    intro e he c
    have hm:e∈actualFirstProtectedCompleteMidReads432 D.rootL D.rootR D.lift L J D.axis:=
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨d,Finset.mem_univ _,List.mem_toFinset.mpr he⟩)
    simp [Pi.smul_apply,h e hm c]
  rw [hh]
  unfold deriv
  rw [fderiv_const_apply]
  simp

theorem actualOldDirectDQCompleteReadOutside432(U:Config N.val)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(q:ActualOldDirectCol432 N)(c:Fin 3)
    (hq:q.1∉actualFirstProtectedCompleteMidReads432 D.rootL D.rootR D.lift L J D.axis):
    actualOldDirectReferenceDQValue432 N U D c q=0:=by
  have h:∀e∈actualFirstProtectedCompleteMidReads432 D.rootL D.rootR D.lift L J D.axis,
      ∀a,actualOldDirectFrameInput432 N q (e,a)=0:=by
    intro e he a
    have hne:(e,a)≠q:=fun h=>hq (by simpa [←congrArg Prod.fst h] using he)
    simp [actualOldDirectFrameInput432,hne]
  unfold actualOldDirectReferenceDQValue432
  rw [actualOldDirectReferenceGermEq432,actualOldDirectProtectedCompleteReadZero432 N U D _ h,zero_mul]
  simp [colorCoeff,traceReal,Matrix.trace]
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldDirectDQCompleteReadOutside432
