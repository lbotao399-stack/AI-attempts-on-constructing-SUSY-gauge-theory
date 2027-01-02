import B7ActualOldOrdinarySharedReferenceTable432
import ActualOldDirectDQColorGaugeFromPhysical432

/-! Identity-channel covariance on the actual shared ordinary table,
without identifying the retained tree with the native FrameOrder tree.
The local weak chosen-minimizer receipts supply the two Hessian units
and actual nonzero connector. Source candidate, no native replay. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativePathJetPrice851
open scoped Matrix BigOperators
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable {cutF:Paper.Lattice N}{V:Config M.val}
local notation "idH"=>actualFirstIdentityChannel432
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)

theorem actualCorrectedIdentityStoredInvJan02 (e:Link N.val):
    actualOldOrdinarySignedNativeStoredInv432 cutF idH e=e:=by
  rcases e with ⟨x,i⟩
  simp [actualOldOrdinarySignedNativeStoredInv432,actualOldOrdinarySignedStoredInv432,
    actualFirstSignedSiteInv432,actualFirstIdentityChannel432]

theorem actualCorrectedIdentityPhysicalColumnJan02
    (U:Config N.val)(D:(Link N.val×Fin 3)→ℝ)(q:Link N.val×Fin 3):
    actualOldOrdinaryPhysicalColumn432 U cutF idH D q=D q:=by
  classical
  rcases q with ⟨e,c⟩
  simp [actualOldOrdinaryPhysicalColumn432,actualOldOrdinarySignedInputColor432,
    actualCorrectedIdentityStoredInvJan02,actualFirstIdentityChannel432]

theorem actualCorrectedSharedIdentityReferenceDQJan02
    (b:Link M.val)(c:Fin 3)(q:Link N.val×Fin 3):
    T.physicalDQ idH b c q=
      actualOldDirectReferenceDQValue432 N
        (actualOldOrdinaryCopiedField432 N step.L V) (T.bond idH b) c q:=by
  unfold ActualOldOrdinarySharedReferenceTable432.physicalDQ
  rw [actualCorrectedIdentityPhysicalColumnJan02]
  unfold ActualOldOrdinarySharedReferenceTable432.referenceDQ
  rw [actualOldOrdinarySignedCopyIdentity432]

local notation "U"=>actualOldOrdinaryCopiedField432 N step.L V
local notation "D" b=>T.bond idH b

theorem actualCorrectedSharedIdentityDQGaugeJan02
    (b:Link M.val)(q:Link N.val×Fin 3)(c:Fin 3)(g:Site N.val→SU2)
    (hHL:IsUnit (actualFrameJacobian U
      (actualOrderedFrameTable (D b).rootL (D b).lift (D b).σL) 0 (D b).zL).det)
    (hHR:IsUnit (actualFrameJacobian U
      (actualOrderedFrameTable (D b).rootR (D b).lift (D b).σR) 0 (D b).zR).det)
    (hr:0<actualOldDirectMeanRadius432
      (actualOldDirectUnnormalizedGerm432 N U (D b) (actualOldDirectFrameInput432 N q)) 0):
    T.physicalDQ idH b c q=
      ∑k:Fin 3,adjColor ((g (D b).rootL)⁻¹) c k*
        actualOldDirectProtectedColor432 N (actualOldJetGaugeField432 g U)
          (actualOldProtectedRecordGauge432 N g (D b))
          (actualOldFrameInputGauge432 g (actualOldDirectFrameInput432 N q)) k:=by
  rw [actualCorrectedSharedIdentityReferenceDQJan02]
  exact actualOldDirectReferenceDQGaugeFromPhysical432 N g U (D b) q c hHL hHR hr

end
end Step17Source.Occupied.Marked
