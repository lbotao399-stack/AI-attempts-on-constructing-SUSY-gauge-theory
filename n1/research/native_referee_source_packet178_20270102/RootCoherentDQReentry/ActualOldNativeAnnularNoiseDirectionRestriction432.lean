import ActualOldNativeLocalReadRestrictionCore432
import ActualOldNativeAnnularDQFlatSupport432
import ActualOldNativeAnnularGaugeFlatDirection432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativePathJetPrice851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
noncomputable section
variable {N:ℕ+}[NeZero N.val]
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{step:ActualOrdinaryHistoryStep}
theorem actualOldNativeAnnularRestrictedNoiseDirection432
    (D:ActualFirstProtectedBondRecord432 N (I:=I) step.L step.J)
    (U:Config N.val)(g:Site N.val→SU2)(w:ActualFrameInput N.val)
    (E:Finset (Link N.val))(c:Fin 3)
    (hComplete:actualFirstProtectedCompleteMidReads432 D.rootL D.rootR D.lift step.L step.J D.axis⊆E)
    (hS:∀d:ActualFirstVariableOffsetChoice step.L step.J,∀f∈actualRouteReads
      ((actualOrderedFrameTable D.rootL D.lift D.σL).site (D.member d))
      (List.replicate step.L (.inl D.axis)),f∈E):
    let wloc:=actualOldNativeMarkReadRestriction432 E w
    let d:=fun q:ActualOldDirectCol432 N=>actualOldDirectProtectedColor432 N
      (actualOldJetGaugeField432 g U) (actualOldProtectedRecordGauge432 N g D)
      (actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q)) c
    (∑q,wloc q*d q)=(∑q,w q*d q) ∧
    (∀f,f∉E→actualOldFrameInputGauge432 g wloc (f,c)=0) ∧ ‖wloc‖≤‖w‖:=by
  intro wloc d
  have hzero(q:ActualOldDirectCol432 N)(hq:q.1∉E):d q=0:=by
    have h:=actualOldDirectProtectedCompleteReadZero432 N (actualOldJetGaugeField432 g U)
      (actualOldProtectedRecordGauge432 N g D) (actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q))
      (fun f hf k=>actualOldNativeAnnularRotatedColumnOutside432 g q f
        (fun he=>hq (he ▸ hComplete hf)) k)
    unfold d actualOldDirectProtectedColor432
    rw [h,zero_mul]
    simp [colorCoeff,traceReal,Matrix.trace]
  refine ⟨?_,?_,?_⟩
  · apply Finset.sum_congr rfl
    intro q _
    by_cases hq:q.1∈E
    · simp [wloc,actualOldNativeMarkReadRestriction432,hq]
    · rw [hzero q hq,mul_zero,mul_zero]
  · intro f hf
    unfold actualOldFrameInputGauge432 actualOldRootColorRotate432
    simp [wloc,actualOldNativeMarkReadRestriction432,hf]
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2
    intro q
    by_cases hq:q.1∈E
    · simpa [wloc,actualOldNativeMarkReadRestriction432,hq] using norm_le_pi_norm w q
    · simp [wloc,actualOldNativeMarkReadRestriction432,hq]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularRestrictedNoiseDirection432
