import ActualOldFrameAmbientYSmooth432
import ActualOldFrameAllOrderInputRead432
import ActualOldFrameAmbientJacobian432

/-! Actual physical complete ordered frame read invariance for
ambient forward/reverse matrix data, hence actual Y and both
partial slopes. The ambient extension can freeze every unread
matrix before applying fixed-stage estimates. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeGroupedPathPrice851
open scoped Matrix BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]
local notation "F"=>ActualOldFrameAmbient432 n
local notation "A"=>ActualFrameInput n

theorem actualOldAmbientPathFieldRead432(F0 F1:F)(a:A)(x:Site n)(p:List Step)
    (h:∀e∈actualRouteReads x p,F0.1 e=F1.1 e ∧ F0.2 e=F1.2 e):
    actualOldAmbientPathMatrix432 F0 a x p=actualOldAmbientPathMatrix432 F1 a x p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    have hs:=h (stepStoredLink x s) (by simp [actualRouteReads])
    have hp:∀e∈actualRouteReads (stepEnd x s) p,F0.1 e=F1.1 e ∧ F0.2 e=F1.2 e:=
      fun e he=>h e (by simp [actualRouteReads,he])
    rw [actualOldAmbientPathMatrix432,actualOldAmbientPathMatrix432,ih _ hp]
    congr 1
    cases s with
    | inl j=>simp [actualOldAmbientStepMatrix432,stepStoredLink] at hs ⊢; rw [hs.1]
    | inr j=>simp [actualOldAmbientStepMatrix432,stepStoredLink] at hs ⊢; rw [hs.2]

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualOldAmbientOrderedPairFieldRead432(F0 F1:F)(a:A)
    (r:Site n)(lift:I→LiftVector)(σ:FrameOrder)(x u:I)(o:FrameOrder)
    (h:∀e∈actualFrameAllOrderTestReads r lift,F0.1 e=F1.1 e ∧ F0.2 e=F1.2 e):
    actualOldAmbientPairMatrix432 F0 (actualOrderedFrameTable r lift σ) a x u o=
      actualOldAmbientPairMatrix432 F1 (actualOrderedFrameTable r lift σ) a x u o:=by
  unfold actualOldAmbientPairMatrix432
  simp only [actualOrderedFrameTable]
  rw [actualOldAmbientPathFieldRead432 F0 F1 a r _ (fun e he=>h e
      (Finset.mem_union_left _ (actualAllOrderPreliminaryLinkMem r lift x σ e he))),
    actualOldAmbientPathFieldRead432 F0 F1 a _ _ (fun e he=>h e
      (actualAllOrderPairLinkMem r lift x u o e he))]
  rw [actualOldAmbientPathFieldRead432 F0 F1 a _ _]
  intro e he
  rw [actualOldFrameReverseRouteReadList432,List.mem_reverse] at he
  exact h e (Finset.mem_union_left _ (actualAllOrderPreliminaryLinkMem r lift u σ e he))

theorem actualOldAmbientOrderedObjectiveFieldRead432(F0 F1:F)(a:A)(r:Site n)(lift:I→LiftVector)(σ:FrameOrder)(z:FrameVec I)
    (h:∀e∈actualFrameAllOrderTestReads r lift,F0.1 e=F1.1 e ∧ F0.2 e=F1.2 e):
    actualOldAmbientObjective432 F0 (actualOrderedFrameTable r lift σ) a z=
      actualOldAmbientObjective432 F1 (actualOrderedFrameTable r lift σ) a z:=by
  unfold actualOldAmbientObjective432
  apply congrArg (fun t:ℝ=>((Fintype.card I:ℝ)^2)⁻¹*t)
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro o _
  rw [actualOldAmbientOrderedPairFieldRead432 F0 F1 a r lift σ x u o h]

theorem actualOldAmbientOrderedYFieldRead432(F0 F1:F)(a:A)(r:Site n)(lift:I→LiftVector)(σ:FrameOrder)(z:FrameVec I)
    (h:∀e∈actualFrameAllOrderTestReads r lift,F0.1 e=F1.1 e ∧ F0.2 e=F1.2 e):
    actualOldAmbientFrameY432 F0 (actualOrderedFrameTable r lift σ) a z=
      actualOldAmbientFrameY432 F1 (actualOrderedFrameTable r lift σ) a z:=by
  have he:(fun z:FrameVec I=>actualOldAmbientObjective432 F0 (actualOrderedFrameTable r lift σ) a z)=
      (fun z:FrameVec I=>actualOldAmbientObjective432 F1 (actualOrderedFrameTable r lift σ) a z):=
    funext (fun z=>actualOldAmbientOrderedObjectiveFieldRead432 F0 F1 a r lift σ z h)
  unfold actualOldAmbientFrameY432
  have hg:actualOldAmbientFrameGradient432 F0 (actualOrderedFrameTable r lift σ) a (frameP *ᵥ z)=
      actualOldAmbientFrameGradient432 F1 (actualOrderedFrameTable r lift σ) a (frameP *ᵥ z):=by
    funext p
    unfold actualOldAmbientFrameGradient432
    rw [he]
  rw [hg]

theorem actualOldAmbientOrderedJacobianFieldRead432(F0 F1:F)(a:A)(r:Site n)(lift:I→LiftVector)(σ:FrameOrder)(z:FrameVec I)
    (h:∀e∈actualFrameAllOrderTestReads r lift,F0.1 e=F1.1 e ∧ F0.2 e=F1.2 e):
    actualOldAmbientJacobian432 F0 (actualOrderedFrameTable r lift σ) a z=
      actualOldAmbientJacobian432 F1 (actualOrderedFrameTable r lift σ) a z:=by
  have he:(fun z:FrameVec I=>actualOldAmbientFrameY432 F0 (actualOrderedFrameTable r lift σ) a z)=
      (fun z:FrameVec I=>actualOldAmbientFrameY432 F1 (actualOrderedFrameTable r lift σ) a z):=
    funext (fun z=>actualOldAmbientOrderedYFieldRead432 F0 F1 a r lift σ z h)
  unfold actualOldAmbientJacobian432
  rw [he]

theorem actualOldAmbientOrderedInputSlopeFieldRead432(F0 F1:F)(a b:A)(r:Site n)(lift:I→LiftVector)(σ:FrameOrder)(z:FrameVec I)
    (h:∀e∈actualFrameAllOrderTestReads r lift,F0.1 e=F1.1 e ∧ F0.2 e=F1.2 e):
    actualOldAmbientInputSlope432 F0 (actualOrderedFrameTable r lift σ) a z b=
      actualOldAmbientInputSlope432 F1 (actualOrderedFrameTable r lift σ) a z b:=by
  have he:(fun a:A=>actualOldAmbientFrameY432 F0 (actualOrderedFrameTable r lift σ) a z)=
      (fun a:A=>actualOldAmbientFrameY432 F1 (actualOrderedFrameTable r lift σ) a z):=
    funext (fun a=>actualOldAmbientOrderedYFieldRead432 F0 F1 a r lift σ z h)
  unfold actualOldAmbientInputSlope432
  rw [he]

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldAmbientOrderedJacobianFieldRead432
#print axioms Step17Source.Occupied.HardTwo.actualOldAmbientOrderedInputSlopeFieldRead432
