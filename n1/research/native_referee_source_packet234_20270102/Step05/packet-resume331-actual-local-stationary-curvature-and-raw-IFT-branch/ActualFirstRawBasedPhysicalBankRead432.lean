import ActualFirstRawPhysicalBasedFrameGerm432
import Step05ActualNativeRawRootedPhysicalSmoothDirect432
import ActualOldNativeRawSharedSiteGeometry432

/-! The same registered actual first shared protected geometry yields
literally the original ordered preliminary + pair + reverse-preliminary
bank of the analytic DQ frame equation. All actual paths and stored
inverses retained, no bank identification by fitted derivatives. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativePathEdit948
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualFrameRowMinimizer851
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualRepairPathCompatibility851
open scoped Matrix BigOperators ContDiff
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualFirstRawTransportReverse432(U:Config n)(x:Site n)(p:List Step):
    signedTransport U (endSigned x p) (reverseGaugeRoute p)=(signedTransport U x p)⁻¹:=by
  induction p generalizing x with
  | nil=>simp [signedTransport,endSigned,reverseGaugeRoute]
  | cons s p ih=>
    simp only [reverseGaugeRoute,endSigned,signedTransport_append,ih]
    rw [actualGaugeReverseEnd]
    have h:stepUnit U (stepEnd x s) (reverseStep s)=(stepUnit U x s)⁻¹:=by
      exact eq_inv_of_mul_eq_one_right (cancel_unit U x s)
    simp only [signedTransport,h,mul_one,mul_inv_rev]

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {N M:ℕ+}{step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (P:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
  (member:Link M.val→TagB→I)
  (decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
  (δF δQ Cn:ℝ)
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
local notation "G"=>actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) P axialDecode member decode δF δQ Cn

theorem actualFirstRawSharedPreliminaryRoot432(y:Site M.val):
    (G).site y ((G).root y)=fineCenter step.L step.hL hNM y:=by
  change endSigned _ (canonicalRoute (P.lift P.r0))=_
  rw [P.rootLift]
  simp [canonicalRoute,axisRoute,endSigned]

theorem actualFirstRawSharedPreliminaryEmpty432(y:Site M.val)(σ:FrameOrder):
    (G).rootPath y ((G).root y) σ=[]:=by
  change actualOrderedLiftRoute σ (P.lift P.r0)=[]
  rw [P.rootLift]
  simp [actualOrderedLiftRoute,axisRoute]

theorem actualFirstRawBasedPhysicalBankRead432(U:Config N.val)(a:ActualFrameInput N.val)
    (y:Site M.val)(σ:FrameOrder):
    actualFirstBasedGroupMatrixBank432
      (actualFirstRawDressedBank432 G y (fun i=>(G).rootPath y i σ)
        (actualOldPhysicalInsertedField432 U a))=
      (fun i j o=>actualFramePairMatrix U
          (actualOrderedFrameTable (fineCenter step.L step.hL hNM y) P.lift σ) a i j o):=by
  funext i j o r s
  unfold actualFirstBasedGroupMatrixBank432 actualFirstRawDressedBank432
    actualFirstRawDressedPrelim432 actualOldPairGauge432
  rw [actualFirstRawSharedPreliminaryRoot432]
  unfold rawPair432
  let W:=actualOrderedFrameTable (fineCenter step.L step.hL hNM y) P.lift σ
  change fundamental (signedTransport (actualOldPhysicalInsertedField432 U a) W.root (W.preliminary i)*
    signedTransport (actualOldPhysicalInsertedField432 U a) (W.site i) (W.pair i j o)*
    (signedTransport (actualOldPhysicalInsertedField432 U a) W.root (W.preliminary j))⁻¹) r s=_
  rw [←actualFirstRawTransportReverse432]
  simp only [rawTopNativeRawInsertedPathGroup432,fund_mul,actualFramePathGroupRead432]
  rfl

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstRawTransportReverse432
#print axioms Step17Source.Occupied.Marked.actualFirstRawBasedPhysicalBankRead432
