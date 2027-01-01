import ActualPaperNativeOrderedReadNoDuplicate432
import ActualOldFrameAllOrderInputReadRebound432

/-! One genuine fine stored-link marked occurrence per nonwrapping
monotone path, and at most three in the actual complete pair word
(preliminary, relative pair, inverse preliminary). The words remain
concatenated, not set-deduplicated. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeGroupedPathPrice851
 XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualFrameCompletedProjector851
noncomputable section
variable {n:ℕ}[NeZero n]
variable {I:Type}[Fintype I][DecidableEq I]

private theorem actualPaperNodupSingleMarkCount432 {α:Type}[DecidableEq α]
    (l:List α)(e:α)(hl:l.Nodup):l.countP (fun f=>decide (f=e))≤1:=by
  induction l with
  | nil=>simp
  | cons a l ih=>
    obtain ⟨hna,hn⟩:=List.nodup_cons.mp hl
    by_cases h:a=e
    · subst a
      have hz:l.countP (fun f=>decide (f=e))=0:=by
        rw [List.countP_eq_zero]
        intro f hf
        simpa using (fun he:f=e=>hna (he ▸ hf))
      simp [hz]
    · simpa [h] using ih hn

theorem actualPaperOrderedStoredSingleMark432
    (x:Site n)(σ:FrameOrder)(d:LiftVector)(h:∀i,(d i).natAbs≤n)(e:Link n):
    (actualRouteReads x (actualOrderedLiftRoute σ d)).countP
      (fun f=>decide (f=e))≤1:=by
  classical
  exact actualPaperNodupSingleMarkCount432 _ e
    (actualPaperOrderedStoredReadsNodup432 x σ d h)

theorem actualPaperActualBasedPairFineMarkMultiplicity432
    (r:Site n)(lift:I→LiftVector)(σ:FrameOrder)(x u:I)(o:FrameOrder)
    (hx:∀j,(lift x j).natAbs≤n)(hu:∀j,(lift u j).natAbs≤n)
    (hp:∀j,((lift u-lift x) j).natAbs≤n)(e:Link n):
    let W:=actualOrderedFrameTable r lift σ
    ((actualRouteReads W.root (W.preliminary x))++
      (actualRouteReads (W.site x) (W.pair x u o))++
      (actualRouteReads (endSigned W.root (W.preliminary u))
        (reverseGaugeRoute (W.preliminary u)))).countP (fun f=>decide (f=e))≤3:=by
  classical
  intro W
  change ((actualRouteReads r (actualOrderedLiftRoute σ (lift x)))++
    (actualRouteReads (W.site x) (actualOrderedLiftRoute o (lift u-lift x)))++
    (actualRouteReads (endSigned r (actualOrderedLiftRoute σ (lift u)))
      (reverseGaugeRoute (actualOrderedLiftRoute σ (lift u))))).countP
      (fun f=>decide (f=e))≤3
  rw [actualOldFrameReverseRouteReadList432]
  simp only [List.countP_append]
  have h1:=actualPaperOrderedStoredSingleMark432 r σ (lift x) hx e
  have h2:=actualPaperOrderedStoredSingleMark432 (W.site x) o (lift u-lift x) hp e
  have h3:=actualPaperNodupSingleMarkCount432
    (actualRouteReads r (actualOrderedLiftRoute σ (lift u))).reverse e
    (List.nodup_reverse.mpr (actualPaperOrderedStoredReadsNodup432 r σ (lift u) hu))
  omega
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPaperOrderedStoredSingleMark432
#print axioms Step17Source.Occupied.Marked.actualPaperActualBasedPairFineMarkMultiplicity432
