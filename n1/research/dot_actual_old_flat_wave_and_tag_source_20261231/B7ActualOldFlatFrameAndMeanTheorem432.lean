import B7ActualOldGaugeOccupiedFlatScalar432
import ActualFrameGradientChordAggregation432
import ActualFirstRecordRootedBondFlatResponse432

/-! Actual original flat zero-frame and nonzero predictor mean
receipts from the literal previous shared site geometry. This
removes explanatory hY/hnz premises of the old flat scalar
constructor by direct finite residual/ordered group algebra.
Native source only; scripts not replayed. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualPredictorTrueMean851
  XuGap.ActualReplicaPlaquette851
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]
variable {I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]

/-- Actual squared pair residual derivative at flat is zero:
the true residual itself is zero, not a Hessian assumption. -/
theorem actualOldFlatFramePartialResidualZero432
    (W:ActualFramePairRoutes n I J)(e:FrameVec I)
    (x u:I)(o:J)(p q:Fin 2)(imag:Bool):
    actualFramePartialResidualSquare432 W 0 0 e x u o p q imag=0:=by
  have h:=actualFramePartialResidualSquareLine432 W 0 0 e x u o p q imag
  have hr:=actualFrameResidualCoordLineTangent432 W (0:ActualFrameInput n) e x u o p q imag
  have hs:=hr.pow 2
  have hz:HasDerivAt (fun t:ℝ=>
      (actualFrameResidualCoord432 W x u o p q imag (0,0+t • e))^2) 0 0:=by
    simpa [actualFrameResidualCoordZero432] using hs
  exact h.unique hz

theorem actualOldFlatFrameGradientZero432 (W:ActualFramePairRoutes n I J):
    actualFrameGradient (fun _=>1) W (0:ActualFrameInput n) (0:FrameVec I)=0:=by
  funext i
  unfold actualFrameGradient
  rw [actualFrameDirectionalGradientChordExact432]
  simp [actualFrameDirectionalGradientChord432,actualOldFlatFramePartialResidualZero432]

theorem actualOldFlatFrameYZero432 (W:ActualFramePairRoutes n I J):
    actualFrameY (fun _=>1) W (0:ActualFrameInput n) (0:FrameVec I)=0:=by
  unfold actualFrameY
  simp [actualOldFlatFrameGradientZero432]

/-- Actual finite ordered group transport on identity copied
field, zero left input, is group identity on every path. -/
theorem actualOldFlatFramePathGroupOne432 (x:Site n)(p:List Step):
    actualFirstFramePathGroup432 (fun _=>1) (0:ActualFrameInput n) x p=1:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    rw [actualFirstFramePathGroup432,ih,mul_one]
    cases s <;> simp [actualFirstFrameStepGroup432,actualOldFrameExpGroupZero432]

variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "H" => ActualFirstSignedChannel432

/-- Exact old copied identity field remains identity under every
true signed ordinary single-grid coordinate pull. -/
theorem actualOldOrdinarySignedCopyFlatOne432
    (step:ActualOrdinaryHistoryStep)(cutF:Paper.Lattice N)(h:H):
    actualOldOrdinarySignedCopyNative432 (M:=M) step cutF (fun _=>1) h=fun _=>1:=by
  have hcopy:actualOldOrdinaryCopiedField432 N step.L (fun _:Link M.val=> (1:SU2))=
      fun _=>1:=by
    funext e
    simp [actualOldOrdinaryCopiedField432,centeredReplica]
  have he:actualFirstSignedMidPullFieldAt432 N h (cutF+1)
      (actualNativeFieldToPaper N cutF (fun _=>1))=
      actualNativeFieldToPaper N cutF (fun _=>1):=by
    have ho:HeldHaar.ownerLink (1:SU2)=(1:Paper.SU2):=
      HeldHaar.ownerSourceMulEquiv.symm.map_one
    funext e
    simp [actualFirstSignedMidPullFieldAt432,actualNativeFieldToPaper,ho]
  unfold actualOldOrdinarySignedCopyNative432 actualOldOrdinaryCopyPaper432
  rw [hcopy,he]
  exact actualNativeFieldToPaper_reindex N cutF _

variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)

namespace ActualOldOrdinarySharedReferenceTable432

theorem flatYZero432 (h:H)(y:Site M.val):
    actualFrameY (actualOldOrdinarySignedCopyNative432 step cutF (fun _=>1) h)
      (actualOrderedFrameTable (fineCenter step.L step.hL hNM y)
        (T.flatSites432 h).lift ((T.flatSites432 h).order y)) 0
      ((T.flatSites432 h).z y)=0:=by
  rw [actualOldOrdinarySignedCopyFlatOne432]
  exact actualOldFlatFrameYZero432 _

def exactFlatTable432:
    ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF (fun _=>1):=
  T.flatTable432 T.flatYZero432

/-- Every actual ordered group sample of the literal flat table
is identity, including its two true endpoint frame paths and the
reverse path in the right endpoint. -/
theorem exactFlatConnectorOne432 (h:H)(b:Link M.val)
    (d:ActualFirstVariableOffsetChoice step.L step.J):
    T.exactFlatTable432.connector h b d=1:=by
  unfold connector actualOldDirectReferenceConnectorGroup432
  rw [actualOldOrdinarySignedCopyFlatOne432]
  simp [actualFirstProtectedConnectorGroup432,actualFirstProtectedRootFrameGroup432,
    actualFirstProtectedRootFrameInverseGroup432,actualOldFlatFramePathGroupOne432,
    bond,actualFirstSharedSiteBondRecord432,exactFlatTable432,flatTable432,
    flatSites432,actualOldFrameExpGroupZero432]

theorem exactFlatMeanNonzero432 (b:Link M.val):
    actualAvg (T.exactFlatTable432.connector actualFirstIdentityChannel432 b)
      (fun _=>(1:ℝ)/(step.L:ℝ)^(4*step.J))≠0:=by
  have hsum:=actualFirstRecordOffsetWeight432 (L:=step.L) (J:=step.J) step.hL
  have he:actualAvg (T.exactFlatTable432.connector actualFirstIdentityChannel432 b)
      (fun _=>(1:ℝ)/(step.L:ℝ)^(4*step.J))=qvec (1:SU2):=by
    unfold actualAvg
    simp_rw [T.exactFlatConnectorOne432]
    rw [←Finset.sum_smul,hsum,one_smul]
  rw [he]
  intro hz
  have h:=qvecNorm (1:SU2)
  rw [hz,norm_zero] at h
  norm_num at h

end ActualOldOrdinarySharedReferenceTable432

variable {Read K:Type}[Fintype K][Nonempty K][DecidableEq K]
variable (S:ActualOldWilsonMeasuredSharedRowState432 N M Read K)

/-- Direct same selected table original (11.3) scalar source,
now the flat zero-frame and nonzero group mean facts produced from
the actual original geometry, not separate numerical premises.
True original gap, spin character and physical old row receipts
remain; corrected source still needed for imported full rows. -/
def actualOldExactSameTableFlatScalar432
    (V:Config M.val)
    (T:ActualOldOrdinarySharedReferenceTable432 (I:=I)
      S.source.measured.template.common.gaugeStep S.source.measured.template.common.hNM
      S.source.measured.template.common.cutF V)
    (uIn β:ℂ)(ap:Fin 4→Bool)(v:ActualPhysicalRowScalars)
    (cut:ℕ)(r dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ):ℂ:=
  actualOldGaugeOccupiedFlatScalar432 S uIn β ap T.exactFlatTable432
    v T.exactFlatMeanNonzero432 cut r dchart cfrozen χfrozen

end Step17Source.Occupied.Marked
