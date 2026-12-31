import ActualOldReverseCompleteRawRecordConstructor432
import ActualOldCompletedGroupActualFinalFlag432
import ActualOldSelectedMarkedInputGroups432
import ActualChronologicalConnectedFullBank432
import ActualChronologicalScalarExtraction432

/-! Original OLD marked/unmodified selected stage. Every genuine external label is retained. The exact complete reverse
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
def actualOldOuterCompletedMarkedRecordFamily432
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
variable (I0:Label→Finset Mark)
variable (valid:∀l,actualOldValidSubsetChain432 (I0 l) (cs l))
variable (R:∀V:Field,∀l:Label,Finset Out→
    RepairTreeRecord (Aux:=Aux)(G:=G)(X:=X) Dref (x V) (p l) (r l) (q l) (len l))

def actualOldOuterCompletedMarkedActivity432(V:Field)(l:Label):
    ActualIntegratedFullActivity (Site:=NativeSite N.val)(ExtLabel:=Mark)(Out:=Out):=
  actualOldCompletedGroupActualFinalFlag432 Dref (x V) (len l) (R V l) (W V)
    (Y l) (Dflag l) (I0 l) (cs l) (valid l)

local notation "Γ" => actualOldOuterCompletedMarkedActivity432
  p r q U treeW treeUnit x len W Y Dflag cs I0 valid R

theorem actualOldOuterCompletedMarkedActivityRead432(V:Field)(l:Label)(out:Finset Out):
    actualOutputCoefficient out (Γ V l).value=
      if actualOutputBadSites (W V)∩Y l=Dflag l then ((R V l) out).read else 0:=
  actualOldCompletedGroupActualFinalFlag_coeff432 Dref (x V) (len l) (R V l)
    (W V) (Y l) (Dflag l) (I0 l) (cs l) (valid l) out

/-- The actual second graph uses only the fixed physical support and
flag roster of this chosen Γ. No numeric equality is asserted for
different output fields, and outer integration is already complete. -/
theorem actualOldOuterCompletedMarkedShapeEq432(V V':Field):
    actualFullActivityShape (Γ V)=actualFullActivityShape (Γ V'):=by
  funext l
  rfl

/-- First full connected log product at fixed V, directly consuming
actual complete original old Γ values, not their conditional inner
Used values. The original ordered tuple and true Ursell stay intact. -/
def actualOldOuterCompletedMarkedRegularBank432
    (V:Field)(odd:Mark→Bool){H:ℕ}(a:ActualFullRegularTuple (Γ V) H):
    ExternalBank (ExtLabel:=Mark)(Out:=Out):=
  actualFullRegularTupleBank (Γ V) odd a

/-- True flagged removal and restoration on the same already
completed Γ. Old selected flagged family and omitted tuple
multiplicities, not new factorizations of the physical law. -/
def actualOldOuterCompletedMarkedRestoreBank432
    (V:Field)(F:Finset Label)(odd:Mark→Bool){H:ℕ}
    (mult:actualFullOmittedRegular (Γ V) F (H:=H)→ℕ):
    ExternalBank (ExtLabel:=Mark)(Out:=Out):=
  actualFullRestoredPackingBank (Γ V) F odd mult

/-- Transport only the true fixed second-graph tuple across outgoing
field evaluations. It is NOT a transport of numerical coefficients. -/
def actualOldOuterCompletedMarkedTupleAt432
    (V V':Field){H:ℕ}(a:ActualFullRegularTuple (Γ V) H):
    ActualFullRegularTuple (Γ V') H:=
  cast (congrArg (fun f=>ActualRegularOrderedTuple f H)
    (actualOldOuterCompletedMarkedShapeEq432 p r q U treeW treeUnit x len W
      Y Dflag cs I0 valid R V V')) a

/-- Actual short regular coefficient family on its own good output
chart, with the actual true identity output still evaluated by each
original complete reference record at identity. -/
def actualOldOuterCompletedMarkedTupleFamily432
    (identity:Field)(odd:Mark→Bool){H:ℕ}
    (a:ActualFullRegularTuple (Γ identity) H)
    (V:Field)(_hv:ActualGood (actualOutputBadSites (W V))
      (actualFullRegularRootedSupport (Γ identity) a)):
    ExternalBank (ExtLabel:=Mark)(Out:=Out):=
  actualFullRegularTupleBank (Γ V) odd
    (actualOldOuterCompletedMarkedTupleAt432 p r q U treeW treeUnit x len W
      Y Dflag cs I0 valid R identity V a)

/-- Existing exact original positive-log scalar extraction, on the
actual outer-completed regular tuple. Actual shortRegular is the
original physical cover eligibility, not a zero-slot test. -/
def actualOldOuterCompletedMarkedShortEmission432
    (identity:Field)(odd:Mark→Bool){H:ℕ}
    (a:ActualFullRegularTuple (Γ identity) H)
    (hi:ActualGood (actualOutputBadSites (W identity))
      (actualFullRegularRootedSupport (Γ identity) a))
    (shortRegular:Bool)(J0:Finset Mark):ℂ:=
  actualChronologicalEmittedScalar (fun V=>actualOutputBadSites (W V))
    (actualFullRegularRootedSupport (Γ identity) a) identity hi
    (actualOldOuterCompletedMarkedTupleFamily432 p r q U treeW treeUnit x len W
      Y Dflag cs I0 valid R identity odd a) shortRegular J0

/-- Direct actual returned short regular bank at V after the same
true scalar extraction. This is only the scalar-reset suboperation;
the original wave/gauge zero restoration contributes its actual
separately numbered terms before the next old E roster is complete. -/
def actualOldOuterCompletedMarkedShortRegularReturn432
    (identity:Field)(odd:Mark→Bool){H:ℕ}
    (a:ActualFullRegularTuple (Γ identity) H)
    (hi:ActualGood (actualOutputBadSites (W identity))
      (actualFullRegularRootedSupport (Γ identity) a))
    (shortRegular:Bool)(V:Field)(J0:Finset Mark):CoeffExt (Out:=Out):=
  actualChronologicalShortRegularReturn (fun V=>actualOutputBadSites (W V))
    (actualFullRegularRootedSupport (Γ identity) a) identity hi
    (actualOldOuterCompletedMarkedTupleFamily432 p r q U treeW treeUnit x len W
      Y Dflag cs I0 valid R identity odd a) shortRegular V J0

/-- Actual additional forced SCALAR EXPONENT (not a final K by
itself). It detects the original failed output predicate, and
its selected exponential factor must join all incident original
flagged groups before the next actual final-K emission. -/
def actualOldOuterCompletedMarkedForcedScalar432
    (identity:Field)(odd:Mark→Bool){H:ℕ}
    (a:ActualFullRegularTuple (Γ identity) H)
    (hi:ActualGood (actualOutputBadSites (W identity))
      (actualFullRegularRootedSupport (Γ identity) a))
    (shortRegular:Bool)(V:Field)(J0:Finset Mark):CoeffExt (Out:=Out):=
  actualChronologicalForcedScalarCorrection (fun V=>actualOutputBadSites (W V))
    (actualFullRegularRootedSupport (Γ identity) a) identity hi
    (actualOldOuterCompletedMarkedTupleFamily432 p r q U treeW treeUnit x len W
      Y Dflag cs I0 valid R identity odd a) shortRegular V J0

theorem actualOldOuterCompletedMarkedScalarSplit432
    (identity:Field)(odd:Mark→Bool){H:ℕ}
    (a:ActualFullRegularTuple (Γ identity) H)
    (hi:ActualGood (actualOutputBadSites (W identity))
      (actualFullRegularRootedSupport (Γ identity) a))
    (shortRegular:Bool)(V:Field)(J0:Finset Mark):
    actualChronologicalMaskedBank (fun V=>actualOutputBadSites (W V))
      (actualFullRegularRootedSupport (Γ identity) a)
      (actualOldOuterCompletedMarkedTupleFamily432 p r q U treeW treeUnit x len W
        Y Dflag cs I0 valid R identity odd a) V J0=
      algebraMap ℂ _ (actualOldOuterCompletedMarkedShortEmission432 p r q U treeW treeUnit
        x len W Y Dflag cs I0 valid R identity odd a hi shortRegular J0)+
      actualOldOuterCompletedMarkedShortRegularReturn432 p r q U treeW treeUnit
        x len W Y Dflag cs I0 valid R identity odd a hi shortRegular V J0+
      actualOldOuterCompletedMarkedForcedScalar432 p r q U treeW treeUnit
        x len W Y Dflag cs I0 valid R identity odd a hi shortRegular V J0:=
  actualChronologicalScalarExtraction_exact _ _ _ _ _ shortRegular V J0

/-- The scalar ledger records a function of the original external
subset. Only J0=∅ is the vacuum W increment. Nonempty J0 is its
actual selected marked scalar emission, not an extra vacuum
normalization; it must be retained in the marked source ledger. -/
def actualOldOuterCompletedMarkedOwnScalarLedger432
    (identity:Field)(odd:Mark→Bool){H:ℕ}
    (a:ActualFullRegularTuple (Γ identity) H)
    (hi:ActualGood (actualOutputBadSites (W identity))
      (actualFullRegularRootedSupport (Γ identity) a))
    (shortRegular:Bool):Finset Mark→ℂ:=
  actualOldOuterCompletedMarkedShortEmission432 p r q U treeW treeUnit x len W
    Y Dflag cs I0 valid R identity odd a hi shortRegular

end
end Step17Source.Occupied.Marked
