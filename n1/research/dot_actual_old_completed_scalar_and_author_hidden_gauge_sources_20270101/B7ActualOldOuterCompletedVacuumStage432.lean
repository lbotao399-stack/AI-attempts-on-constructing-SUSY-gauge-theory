import ActualOldReverseCompleteRawRecordConstructor432
import ActualOldCompletedGroupActualFinalFlag432
import ActualOldSelectedMarkedInputGroups432
import ActualChronologicalConnectedFullBank432
import ActualChronologicalScalarExtraction432

/-! Original OLD unmarked selected stage. The exact complete reverse
RepairTreeRecord is read for each literal first component Γ before
any original second-log or flagged-restoration product. A fixed
structural label family is independent of the outgoing V; true
callback shapes/complete source population remain original receipts.
Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap
open XuGap.ActualCompleteRepairTreeLiftSeamSource
open XuGap.ActualRepairInstructionJoint948 XuGap.ActualRepairInstructionCycleWeight948
open XuGap.ActualStationaryCompleteRawRead944 XuGap.ActualStationaryCompleteRepairSigned944
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualExteriorCoefficientRead851
open XuGap.ActualFlaggedCorrectionOwner851
open XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualOutputBadMagnitudeCoverage851
  XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
noncomputable section
variable {Mark:Type}[Fintype Mark][LinearOrder Mark]

/-- Literal unmarked vacuum has no mark groups but retains the
entire original numbered prior-role subset chain. Empty external
I does not imply that the original role list has length zero. -/
theorem actualOldUnmarkedChainHasNoMarkedGroups432
    (cs:List (Finset Mark×Finset Mark))(h:actualOldValidSubsetChain432 ∅ cs):
    actualOldMarkedInputGroups432 cs=[]:=by
  induction cs with
  | nil=>rfl
  | cons q cs ih=>
    rcases q with ⟨I,J⟩
    rcases h with ⟨_,hu,hv⟩
    have hI:I=∅:=Finset.eq_empty_iff_forall_notMem.mpr (by
      intro a ha
      have ha':a∈I∪J:=Finset.mem_union_left _ ha
      simpa [hu] using ha')
    have hJ:J=∅:=Finset.eq_empty_iff_forall_notMem.mpr (by
      intro a ha
      have ha':a∈I∪J:=Finset.mem_union_right _ ha
      simpa [hu] using ha')
    have htail:actualOldValidSubsetChain432 ∅ cs:=by simpa [hJ] using hv
    simp [actualOldMarkedInputGroups432,hI,ih htail]

variable {N:ℕ+}{Label Field:Type}[Fintype Label][DecidableEq Label]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
local notation "Out" => SignedSlot (Slot N.val)
variable {n m:ℕ}{S:Type*}{A B T I J:Type*}
  [Fintype A][Nonempty A][Fintype B][Nonempty B]
  [Fintype T][Fintype I][Fintype J]
variable {C Aux G X:Type*}[Fintype C][DecidableEq C][Fintype Aux][DecidableEq Aux]
  [Fintype G][Fintype X]
variable (p:Label→Site m→Prop)(r:Label→Link m→Prop)(q:Label→Site m→Prop)
  [∀l,DecidablePred (p l)][∀l,DecidablePred (r l)][∀l,DecidablePred (q l)]
variable {Fi Bo Co Ke:Type}[Fintype Fi][Fintype Bo][Fintype Co][Fintype Ke]
  [DecidableEq Fi][DecidableEq Bo][DecidableEq Co]{nIn:ℕ}[NeZero nIn]
variable (U:S→Config n)(treeW:Site m→T→ℝ)(treeUnit:∀s,∑t:T,treeW s t=1)
local notation "Dref"=>actualOldReverseFullRawReference432 U treeW treeUnit (I:=I)(J:=J)
variable (x:Field→S)(len:Label→C→ℕ)
variable (W:Field→Input (n:=nIn)(m:=N.val)(F:=Fi)(B:=Bo)(C:=Co)(K:=Ke))

/-- Construct each original actual reverse completed Γ record from
its actual local Used observer. Not a free outer-coefficient value:
same true uniform dϑ, genuine tree law, frozen probability Haar and
complete repair reference by the original constructor. The actual
per-label localF is the fixed-V complete original one-used source. -/
def actualOldOuterCompletedVacuumRecordFamily432
    (localF:∀V:Field,∀l:Label,Finset Out→
      ({s:Site m//p l s}→A)→({e:Link m//r l e}→B)→
      ({s:Site m//q l s}→T)→(I→SU2)→AuxObserver (Aux:=Aux)(G:=G)(X:=X) (len l))
    (hInt:∀V:Field,∀l:Label,∀out:Finset Out,∀tag:OriginalWholeTag944 m A B (Site m→T),
      MeasureTheory.Integrable (fun F:(I⊕J)→SU2=>repairAuxRead (len l)
        (actualOldReverseLocalObserverLift432 (len l) (localF V l out) (tag,F)))
        (MeasureTheory.Measure.pi fun _ :(I⊕J)=>gaugeHaar)):
    ∀V:Field,∀l:Label,Finset Out→
      RepairTreeRecord (Aux:=Aux)(G:=G)(X:=X) Dref (x V) (p l) (r l) (q l) (len l):=
  fun V l out=>actualOldReverseCompleteLocalRecord432 U treeW treeUnit
    (x V) (len l) (localF V l out) (hInt V l out)

/-- Same numbered physical Γ labels and actual X,D before V is
evaluated; each actual callback group is completely outer-averaged.
One proof-only normalized raw Haar bank may have unused pads;
the actual physical p/r/q and X do not include dummy reads.
The actual per-label Used callback, including the whole original
moving-U likelihood and all signed source terms, is inside its R. -/
variable (Y Dflag:Label→Finset (NativeSite N.val))
variable (cs:Label→List (Finset Mark×Finset Mark))
variable (valid:∀l,actualOldValidSubsetChain432 ∅ (cs l))
variable (R:∀V:Field,∀l:Label,Finset Out→
    RepairTreeRecord (Aux:=Aux)(G:=G)(X:=X) Dref (x V) (p l) (r l) (q l) (len l))

def actualOldOuterCompletedVacuumActivity432(V:Field)(l:Label):
    ActualIntegratedFullActivity (Site:=NativeSite N.val)(ExtLabel:=Mark)(Out:=Out):=
  actualOldCompletedGroupActualFinalFlag432 Dref (x V) (len l) (R V l) (W V)
    (Y l) (Dflag l) ∅ (cs l) (valid l)

local notation "Γ" => actualOldOuterCompletedVacuumActivity432
  p r q U treeW treeUnit x len W Y Dflag cs valid R

theorem actualOldOuterCompletedVacuumActivityRead432(V:Field)(l:Label)(out:Finset Out):
    actualOutputCoefficient out (Γ V l).value=
      if actualOutputBadSites (W V)∩Y l=Dflag l then ((R V l) out).read else 0:=
  actualOldCompletedGroupActualFinalFlag_coeff432 Dref (x V) (len l) (R V l)
    (W V) (Y l) (Dflag l) ∅ (cs l) (valid l) out

theorem actualOldOuterCompletedVacuumActivityUnmarked432(V:Field)(l:Label):
    (Γ V l).markedInput=[]:=by
  rw [(actualOldCompletedGroupActualFinalFlag_shape432 Dref (x V) (len l)
    (R V l) (W V) (Y l) (Dflag l) ∅ (cs l) (valid l)).2.2]
  exact actualOldUnmarkedChainHasNoMarkedGroups432 (cs l) (valid l)

/-- The actual second graph uses only the fixed physical support and
flag roster of this chosen Γ. No numeric equality is asserted for
different output fields, and outer integration is already complete. -/
theorem actualOldOuterCompletedVacuumShapeEq432(V V':Field):
    actualFullActivityShape (Γ V)=actualFullActivityShape (Γ V'):=by
  funext l
  rfl

/-- First full connected log product at fixed V, directly consuming
actual complete original old Γ values, not their conditional inner
Used values. The original ordered tuple and true Ursell stay intact. -/
def actualOldOuterCompletedVacuumRegularBank432
    (V:Field)(odd:Mark→Bool){H:ℕ}(a:ActualFullRegularTuple (Γ V) H):
    ExternalBank (ExtLabel:=Mark)(Out:=Out):=
  actualFullRegularTupleBank (Γ V) odd a

/-- True flagged removal and restoration on the same already
completed Γ. Old selected flagged family and omitted tuple
multiplicities, not new factorizations of the physical law. -/
def actualOldOuterCompletedVacuumRestoreBank432
    (V:Field)(F:Finset Label)(odd:Mark→Bool){H:ℕ}
    (mult:actualFullOmittedRegular (Γ V) F (H:=H)→ℕ):
    ExternalBank (ExtLabel:=Mark)(Out:=Out):=
  actualFullRestoredPackingBank (Γ V) F odd mult

/-- Transport only the true fixed second-graph tuple across outgoing
field evaluations. It is NOT a transport of numerical coefficients. -/
def actualOldOuterCompletedVacuumTupleAt432
    (V V':Field){H:ℕ}(a:ActualFullRegularTuple (Γ V) H):
    ActualFullRegularTuple (Γ V') H:=
  cast (congrArg (fun f=>ActualRegularOrderedTuple f H)
    (actualOldOuterCompletedVacuumShapeEq432 p r q U treeW treeUnit x len W
      Y Dflag cs valid R V V')) a

/-- Actual short regular coefficient family on its own good output
chart, with the actual true identity output still evaluated by each
original complete reference record at identity. -/
def actualOldOuterCompletedVacuumTupleFamily432
    (identity:Field)(odd:Mark→Bool){H:ℕ}
    (a:ActualFullRegularTuple (Γ identity) H)
    (V:Field)(_hv:ActualGood (actualOutputBadSites (W V))
      (actualFullRegularRootedSupport (Γ identity) a)):
    ExternalBank (ExtLabel:=Mark)(Out:=Out):=
  actualFullRegularTupleBank (Γ V) odd
    (actualOldOuterCompletedVacuumTupleAt432 p r q U treeW treeUnit x len W
      Y Dflag cs valid R identity V a)

/-- Existing exact original positive-log scalar extraction, on the
actual outer-completed regular tuple. Actual shortRegular is the
original physical cover eligibility, not a zero-slot test. -/
def actualOldOuterCompletedVacuumShortEmission432
    (identity:Field)(odd:Mark→Bool){H:ℕ}
    (a:ActualFullRegularTuple (Γ identity) H)
    (hi:ActualGood (actualOutputBadSites (W identity))
      (actualFullRegularRootedSupport (Γ identity) a))
    (shortRegular:Bool):ℂ:=
  actualChronologicalEmittedScalar (fun V=>actualOutputBadSites (W V))
    (actualFullRegularRootedSupport (Γ identity) a) identity hi
    (actualOldOuterCompletedVacuumTupleFamily432 p r q U treeW treeUnit x len W
      Y Dflag cs valid R identity odd a) shortRegular ∅

/-- Direct actual returned short regular bank at V after the same
true scalar extraction. This is only the scalar-reset suboperation;
the original wave/gauge zero restoration contributes its actual
separately numbered terms before the next old E roster is complete. -/
def actualOldOuterCompletedVacuumShortRegularReturn432
    (identity:Field)(odd:Mark→Bool){H:ℕ}
    (a:ActualFullRegularTuple (Γ identity) H)
    (hi:ActualGood (actualOutputBadSites (W identity))
      (actualFullRegularRootedSupport (Γ identity) a))
    (shortRegular:Bool)(V:Field):CoeffExt (Out:=Out):=
  actualChronologicalShortRegularReturn (fun V=>actualOutputBadSites (W V))
    (actualFullRegularRootedSupport (Γ identity) a) identity hi
    (actualOldOuterCompletedVacuumTupleFamily432 p r q U treeW treeUnit x len W
      Y Dflag cs valid R identity odd a) shortRegular V ∅

/-- Actual additional forced SCALAR EXPONENT (not a final K by
itself). It detects the original failed output predicate, and
its selected exponential factor must join all incident original
flagged groups before the next actual final-K emission. -/
def actualOldOuterCompletedVacuumForcedScalar432
    (identity:Field)(odd:Mark→Bool){H:ℕ}
    (a:ActualFullRegularTuple (Γ identity) H)
    (hi:ActualGood (actualOutputBadSites (W identity))
      (actualFullRegularRootedSupport (Γ identity) a))
    (shortRegular:Bool)(V:Field):CoeffExt (Out:=Out):=
  actualChronologicalForcedScalarCorrection (fun V=>actualOutputBadSites (W V))
    (actualFullRegularRootedSupport (Γ identity) a) identity hi
    (actualOldOuterCompletedVacuumTupleFamily432 p r q U treeW treeUnit x len W
      Y Dflag cs valid R identity odd a) shortRegular V ∅

theorem actualOldOuterCompletedVacuumScalarSplit432
    (identity:Field)(odd:Mark→Bool){H:ℕ}
    (a:ActualFullRegularTuple (Γ identity) H)
    (hi:ActualGood (actualOutputBadSites (W identity))
      (actualFullRegularRootedSupport (Γ identity) a))
    (shortRegular:Bool)(V:Field):
    actualChronologicalMaskedBank (fun V=>actualOutputBadSites (W V))
      (actualFullRegularRootedSupport (Γ identity) a)
      (actualOldOuterCompletedVacuumTupleFamily432 p r q U treeW treeUnit x len W
        Y Dflag cs valid R identity odd a) V ∅=
      algebraMap ℂ _ (actualOldOuterCompletedVacuumShortEmission432 p r q U treeW treeUnit
        x len W Y Dflag cs valid R identity odd a hi shortRegular)+
      actualOldOuterCompletedVacuumShortRegularReturn432 p r q U treeW treeUnit
        x len W Y Dflag cs valid R identity odd a hi shortRegular V+
      actualOldOuterCompletedVacuumForcedScalar432 p r q U treeW treeUnit
        x len W Y Dflag cs valid R identity odd a hi shortRegular V:=
  actualChronologicalScalarExtraction_exact _ _ _ _ _ shortRegular V ∅

/-- Direct identity formula from the actual fixed tuple, no new
physical log or average is computed after this extraction. -/
theorem actualOldOuterCompletedVacuumShortEmissionEq432
    (identity:Field)(odd:Mark→Bool){H:ℕ}
    (a:ActualFullRegularTuple (Γ identity) H)
    (hi:ActualGood (actualOutputBadSites (W identity))
      (actualFullRegularRootedSupport (Γ identity) a))
    (shortRegular:Bool):
    actualOldOuterCompletedVacuumShortEmission432
      p r q U treeW treeUnit x len W Y Dflag cs valid R identity odd a hi shortRegular=
    if shortRegular then actualOutputCoefficient ∅ (actualFullRegularTupleBank (Γ identity) odd a ∅)
      else 0:=by
  unfold actualOldOuterCompletedVacuumShortEmission432 actualChronologicalEmittedScalar
  split
  · unfold actualOwnShortScalar actualOldOuterCompletedVacuumTupleFamily432
      actualOldOuterCompletedVacuumTupleAt432
    rfl
  · rfl

/-- The selected numbered actual regular tuple list has ONE original
owned anchor per ticket. The true identity output and original short
selector must match the actual generated stage; this is not every
rootHit incidence or every exterior zero-output coefficient. -/
def actualOldOuterCompletedVacuumShortScalarSum432
    (identity:Field)(odd:Mark→Bool){H:ℕ}
    (selected:List (ActualFullRegularTuple (Γ identity) H))
    (hi:∀a:ActualFullRegularTuple (Γ identity) H,
      ActualGood (actualOutputBadSites (W identity))
        (actualFullRegularRootedSupport (Γ identity) a))
    (shortRegular:ActualFullRegularTuple (Γ identity) H→Bool):ℂ:=
  (selected.map (fun a=>actualOldOuterCompletedVacuumShortEmission432
    p r q U treeW treeUnit x len W Y Dflag cs valid R
      identity odd a (hi a) (shortRegular a))).sum

end
end Step17Source.Occupied.Marked
