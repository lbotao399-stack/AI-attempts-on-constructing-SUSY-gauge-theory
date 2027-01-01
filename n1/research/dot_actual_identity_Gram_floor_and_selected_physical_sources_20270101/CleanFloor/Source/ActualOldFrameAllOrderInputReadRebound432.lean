import ActualOldDirectReferenceDQCore432
import ActualProtectedRecordCompleteReadCoreRebound432
import OriginalActualNativeGroupedPathPrice851

/-! Literal actual selected ordered frame a-input read support:
all preliminary orders and all original pair orders, not a
numerical-zero inferred mask. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativePathEdit948 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualFrameCompletedProjector851
open scoped Matrix BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualOldFrameReverseStoredLink432 (x:Site n)(s:Step):
    stepStoredLink (stepEnd x s) (reverseStep s)=stepStoredLink x s:=by
  cases s <;> simp [stepStoredLink,stepEnd,reverseStep,retreat_advance]

theorem actualOldFrameReverseRouteReadList432 (x:Site n)(p:List Step):
    actualRouteReads (endSigned x p) (reverseGaugeRoute p)=(actualRouteReads x p).reverse:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    simp only [endSigned,reverseGaugeRoute,routeReads_append,actualGaugeReverseEnd,
      actualRouteReads,List.reverse_cons]
    rw [ih,actualOldFrameReverseStoredLink432]

theorem actualOldFrameStepInputRead432(U:Config n)(a b:ActualFrameInput n)(x:Site n)(s:Step)
    (h:∀c,a (stepStoredLink x s,c)=b (stepStoredLink x s,c)):
    actualFrameStepMatrix U a x s=actualFrameStepMatrix U b x s:=by
  cases s with
  | inl j=>
    have he:(fun c=>a ((x,j),c))=(fun c=>b ((x,j),c)):=by funext c; exact h c
    simp [actualFrameStepMatrix,he]
  | inr j=>
    have he:(fun c=>-a ((retreat x j,j),c))=(fun c=>-b ((retreat x j,j),c)):=by
      funext c
      exact congrArg Neg.neg (h c)
    simp [actualFrameStepMatrix,he]

theorem actualOldFramePathInputRead432(U:Config n)(a b:ActualFrameInput n)(x:Site n)(p:List Step)
    (h:∀e∈actualRouteReads x p,∀c,a (e,c)=b (e,c)):
    actualFramePathMatrix U a x p=actualFramePathMatrix U b x p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    simp only [actualFramePathMatrix]
    rw [actualOldFrameStepInputRead432 U a b x s (fun c=>h _ (by simp [actualRouteReads]) c),
      ih (stepEnd x s) (fun e he c=>h e (by simp [actualRouteReads,he]) c)]

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualAllOrderPreliminaryLinkMem (r:Site n)(lift:I→LiftVector)
    (x:I)(σ:FrameOrder)(e:Link n)
    (he:e∈actualRouteReads r (actualOrderedLiftRoute σ (lift x))):
    e∈actualAllOrderPreliminaryReads r lift:=by
  classical
  exact Finset.mem_biUnion.mpr ⟨x,Finset.mem_univ _,Finset.mem_biUnion.mpr
    ⟨σ,Finset.mem_univ _,List.mem_toFinset.mpr he⟩⟩

theorem actualOldOrderedFramePairInputRead432(U:Config n)(a b:ActualFrameInput n)
    (r:Site n)(lift:I→LiftVector)(σ:FrameOrder)(x u:I)(o:FrameOrder)
    (h:∀e∈actualFrameAllOrderTestReads r lift,∀c,a (e,c)=b (e,c)):
    actualFramePairMatrix U (actualOrderedFrameTable r lift σ) a x u o=
      actualFramePairMatrix U (actualOrderedFrameTable r lift σ) b x u o:=by
  unfold actualFramePairMatrix
  simp only [actualOrderedFrameTable]
  rw [actualOldFramePathInputRead432 U a b r _ (fun e he c=>h e
      (Finset.mem_union_left _ (actualAllOrderPreliminaryLinkMem r lift x σ e he)) c),
    actualOldFramePathInputRead432 U a b _ _ (fun e he c=>h e
      (actualAllOrderPairLinkMem r lift x u o e he) c)]
  rw [actualOldFramePathInputRead432 U a b _ _]
  intro e he c
  rw [actualOldFrameReverseRouteReadList432,List.mem_reverse] at he
  exact h e (Finset.mem_union_left _ (actualAllOrderPreliminaryLinkMem r lift u σ e he)) c

theorem actualOldOrderedFrameYInputRead432(U:Config n)(a b:ActualFrameInput n)
    (r:Site n)(lift:I→LiftVector)(σ:FrameOrder)(z:FrameVec I)
    (h:∀e∈actualFrameAllOrderTestReads r lift,∀c,a (e,c)=b (e,c)):
    actualFrameY U (actualOrderedFrameTable r lift σ) a z=
      actualFrameY U (actualOrderedFrameTable r lift σ) b z:=by
  have hobj:(fun z:FrameVec I=>actualFrameObjective U (actualOrderedFrameTable r lift σ) a z)=
      (fun z:FrameVec I=>actualFrameObjective U (actualOrderedFrameTable r lift σ) b z):=by
    funext z
    unfold actualFrameObjective
    apply congrArg (fun t:ℝ=>((Fintype.card I:ℝ)^2)⁻¹*t)
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro o _
    rw [actualOldOrderedFramePairInputRead432 U a b r lift σ x u o h]
  unfold actualFrameY
  have hg:actualFrameGradient U (actualOrderedFrameTable r lift σ) a (frameP *ᵥ z)=
      actualFrameGradient U (actualOrderedFrameTable r lift σ) b (frameP *ᵥ z):=by
    funext p
    unfold actualFrameGradient
    rw [hobj]
  rw [hg]

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrderedFrameYInputRead432
