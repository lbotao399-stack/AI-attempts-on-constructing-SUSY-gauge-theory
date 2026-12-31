import B7ActualOldGaugeOccupiedFlatScalar432
import B7ActualOldOuterCompletedVacuumStage432

/-! Literal original Reset (7) scalar increment. Actual complete
old same-table flat gauge factor, zero-wave physical spin Gram,
the actual moved flat trial-wave difference, and actual owned
short scalar values after full per-Γ outer integration. No
separate reference or normalization by the physical Z. Source only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Marked.VariableHistory
open XuGap.OriginalOccupiedBandBilinearPole851
open Matrix
open XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedAffineMask851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualPredictorTrueMean851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{Read I J:Type}
  [Fintype I][Nonempty I][DecidableEq I][Fintype J][Nonempty J][DecidableEq J]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (S:ActualOldWilsonMeasuredSharedRowState432 N M Read J)

def actualOldResetFlatGaugeLog432
    (β:ℂ)
    (T0:ActualOldOrdinarySharedReferenceTable432 (I:=I)
      S.source.measured.template.common.gaugeStep S.source.measured.template.common.hNM
      S.source.measured.template.common.cutF (fun _=>1))
    (v:ActualPhysicalRowScalars)
    (hnz0:∀b:Link M.val,actualAvg (T0.connector actualFirstIdentityChannel432 b)
      (fun _=>(1:ℝ)/(S.source.measured.template.common.gaugeStep.L:ℝ)^
        (4*S.source.measured.template.common.gaugeStep.J))≠0)
    (cut:ℕ)(r dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ):ℂ:=
  let C:=S.source.measured.template.common
  let Ahat:=actualOldMeasuredFlatGram432 S T0 v hnz0 cut r dchart cfrozen χfrozen
  - (Fintype.card (Link M.val):ℂ)*
      Complex.log (XuGap.actualOldComplexBondZ432 ((C.gaugeStep.κ:ℂ)*β))+
    (actualOldMeasuredNonTreeCount432 S:ℂ)*
      ((Real.log (actualOldNativeHaarOrigin432):ℂ)+(3/2:ℂ)*Complex.log ((2*Real.pi:ℂ)/β))-
    (1/2:ℂ)*(Real.log Ahat.det:ℂ)

/-- Literal actual two modified spin compression columns on the
same fixed ordinary history. Only the S-derived entries acquire
exp(ω/2). The sharp transpose at -p uses the SAME analytic ω. -/
def actualOldFlatTrialAF432(step:ActualOrdinaryHistoryStep)(p:HistMomentum)(ω:ℂ):
    Matrix (ActualCellCompression step.L) (ActualCellSpin step.L) ℂ:=
  fun i j=>match i with
  | .inl _=>actualFirstVariableCellAF step.L (step.J-1) p i j
  | .inr _=>Complex.exp (ω/2)*actualFirstVariableCellAF step.L (step.J-1) p i j

def actualOldFlatTrialAG432(step:ActualOrdinaryHistoryStep)(p:HistMomentum)(ω:ℂ):
    Matrix (ActualCellCompression step.L) (Fin 4) ℂ:=
  fun i j=>match i with
  | .inl _=>Complex.exp (ω/2)*actualFirstVariableCellAG step.L (step.J-1) p i j
  | .inr _=>actualFirstVariableCellAG step.L (step.J-1) p i j

def actualOldFlatTrialCellGram432(step:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(p:HistMomentum)(ω:ℂ):
    Matrix (ActualCellCompression step.L) (ActualCellCompression step.L) ℂ:=
  let P:=actualHistoryCellFineBand step tail p
  let H:=actualHistoryBandProjection (step::tail) p
  let AF:=actualOldFlatTrialAF432 step p ω
  let AG:=actualOldFlatTrialAG432 step p ω
  AF*P*(actualOldFlatTrialAF432 step (-p) ω)ᵀ+
    AG*(1-H)*(actualOldFlatTrialAG432 step (-p) ω)ᵀ

theorem actualOldFlatTrialCellGramZero432(step:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(p:HistMomentum):
    actualOldFlatTrialCellGram432 step tail p 0=actualHistoryCellGram step tail p:=by
  have hf:∀p,actualOldFlatTrialAF432 step p 0=actualFirstVariableCellAF step.L (step.J-1) p:=by
    intro p
    ext i j
    cases i <;> simp [actualOldFlatTrialAF432]
  have hg:∀p,actualOldFlatTrialAG432 step p 0=actualFirstVariableCellAG step.L (step.J-1) p:=by
    intro p
    ext i j
    cases i <;> simp [actualOldFlatTrialAG432]
  simp [actualOldFlatTrialCellGram432,actualHistoryCellGram,hf,hg]

/-- Full physical trial-flat contour scalar difference as finite
Fourier determinant ratio, on the original small analytic wave disk
where every cell ratio is near 1. The full color multiplicity is 3
and lambda is the signed positive compression determinant on real
data; sharp continuation of same wave gives half logdet. This
includes the total wave multiplier implemented by the scaled S
columns, not another external exp factor. -/
def actualOldFlatTrialScalarDelta432(ap:Fin 4→Bool)(ω:ℂ):ℂ:=
  let C:=S.source.measured.template.common
  (3/2:ℂ)*∑k:Fin 4→Fin M.val,
    let p:=actualOldPhysicalMomentum432 ap k
    Complex.log ((actualOldFlatTrialCellGram432 C.gaugeStep C.gaugeHs.reverse p ω).det/
      (actualHistoryCellGram C.gaugeStep C.gaugeHs.reverse p).det)

/-- Same actual flat trial wave split: The actual full finite delta equals the signed complete contour flatω−flat0 sum on the genuine admitted free analytic bank, and cshort the true separately
numbered short scalar sum (including any original r=−1 entries once)
from actualOldOuterCompletedVacuumShortScalarSum432. Not arbitrary
volume shifts; their exact source registration remains explicit. -/
def actualOldResetIncrement432
    (β:ℂ)(ap:Fin 4→Bool)
    (T0:ActualOldOrdinarySharedReferenceTable432 (I:=I)
      S.source.measured.template.common.gaugeStep S.source.measured.template.common.hNM
      S.source.measured.template.common.cutF (fun _=>1))
    (v:ActualPhysicalRowScalars)
    (hnz0:∀b:Link M.val,actualAvg (T0.connector actualFirstIdentityChannel432 b)
      (fun _=>(1:ℝ)/(S.source.measured.template.common.gaugeStep.L:ℝ)^
        (4*S.source.measured.template.common.gaugeStep.J))≠0)
    (cut:ℕ)(r dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
    (ω cshort:ℂ):ℂ:=
  actualOldResetFlatGaugeLog432 S β T0 v hnz0 cut r dchart cfrozen χfrozen+
    (actualOldFlatOccupiedLog432 (M:=M) S ap:ℂ)+actualOldFlatTrialScalarDelta432 S ap ω+cshort

section CompletedScalar
open XuGap.ActualCompleteRepairTreeLiftSeamSource
open XuGap.ActualRepairInstructionJoint948 XuGap.ActualRepairInstructionCycleWeight948
open XuGap.ActualStationaryCompleteRawRead944
open MeasureTheory
open XuGap.ActualFlaggedCorrectionOwner851
open XuGap.ActualExteriorCoefficientRead851
open XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualOutputBadMagnitudeCoverage851

variable {Mark Label State A B T Iraw Jraw C Aux G X Fi Bo Co Ke:Type}
  [Fintype Mark][LinearOrder Mark][Fintype Label][DecidableEq Label]
  [LinearOrder (SignedSlot (Slot M.val))]
  [Fintype A][Nonempty A][Fintype B][Nonempty B][Fintype T]
  [Fintype Iraw][Fintype Jraw][Fintype C][DecidableEq C]
  [Fintype Aux][DecidableEq Aux][Fintype G][Fintype X]
  [Fintype Fi][Fintype Bo][Fintype Co][Fintype Ke]
  [DecidableEq Fi][DecidableEq Bo][DecidableEq Co]

variable (p:Label→Site M.val→Prop)(rr:Label→Link M.val→Prop)(q:Label→Site M.val→Prop)
  [∀l,DecidablePred (p l)][∀l,DecidablePred (rr l)][∀l,DecidablePred (q l)]
variable (rawState:State→Config N.val)(treeW:Site M.val→T→ℝ)
    (treeUnit:∀s,∑t:T,treeW s t=1)
local notation "Dref" => actualOldReverseFullRawReference432 rawState treeW treeUnit (I:=Iraw)(J:=Jraw)
variable (x:Config M.val→State)(len:Label→C→ℕ)
variable (W:Config M.val→Input (n:=N.val)(m:=M.val)(F:=Fi)(B:=Bo)(C:=Co)(K:=Ke))
variable (Y Dflag:Label→Finset (NativeSite M.val))
variable (cs:Label→List (Finset Mark×Finset Mark))
variable (valid:∀l,actualOldValidSubsetChain432 ∅ (cs l))
variable (localF:∀V:Config M.val,∀l:Label,Finset (SignedSlot (Slot M.val))→
      ({s:Site M.val//p l s}→A)→({e:Link M.val//rr l e}→B)→
      ({s:Site M.val//q l s}→T)→(Iraw→SU2)→
        AuxObserver (Aux:=Aux)(G:=G)(X:=X) (len l))
variable (hInt:∀V:Config M.val,∀l:Label,∀out:Finset (SignedSlot (Slot M.val)),
    ∀tag:OriginalWholeTag944 M.val A B (Site M.val→T),
      Integrable (fun F:(Iraw⊕Jraw)→SU2=>repairAuxRead (len l)
        (actualOldReverseLocalObserverLift432 (len l) (localF V l out) (tag,F)))
        (Measure.pi fun _ :(Iraw⊕Jraw)=>gaugeHaar))
local notation "R" => actualOldOuterCompletedVacuumRecordFamily432
  p rr q rawState treeW treeUnit x len localF hInt
local notation "Γ" => actualOldOuterCompletedVacuumActivity432
  p rr q rawState treeW treeUnit x len W Y Dflag cs valid R
local notation "IdV" => (fun _ :Link M.val=> (1:SU2))

/-- Direct literal U_s value from the true old completed regular
activities at their identity OUTPUT, with the original short tuple
list/eligibility, and the very same actual stage flat normalization.
The full actual path tail and physical label/owner/identity chart
registration are required, not inferred from this finite evaluator. -/
def actualOldResetIncrementFromCompletedOuter432
    (β:ℂ)
    (T0:ActualOldOrdinarySharedReferenceTable432 (I:=I)
      S.source.measured.template.common.gaugeStep S.source.measured.template.common.hNM
      S.source.measured.template.common.cutF (fun _=>1))
    (v:ActualPhysicalRowScalars)
    (hnz0:∀b:Link M.val,actualAvg (T0.connector actualFirstIdentityChannel432 b)
      (fun _=>(1:ℝ)/(S.source.measured.template.common.gaugeStep.L:ℝ)^
        (4*S.source.measured.template.common.gaugeStep.J))≠0)
    (cut:ℕ)(r dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
    (ω:ℂ)(odd:Mark→Bool){H:ℕ}
    (_hV:∀V,(W V).V=V)
    (selected:List (ActualFullRegularTuple (Γ IdV) H))
    (hi:∀a:ActualFullRegularTuple (Γ IdV) H,
      ActualGood (actualOutputBadSites (W IdV)) (actualFullRegularRootedSupport (Γ IdV) a))
    (shortRegular:ActualFullRegularTuple (Γ IdV) H→Bool):ℂ:=
  actualOldResetIncrement432 S β (fun _=>true) T0 v hnz0 cut r dchart cfrozen χfrozen ω
    (actualOldOuterCompletedVacuumShortScalarSum432 p rr q rawState treeW treeUnit
      x len W Y Dflag cs valid R IdV odd selected hi shortRegular)

end CompletedScalar

end
end Step17Source.Occupied.Marked
