import ActualOriginalMaskedVariableWickJan02
import ActualOriginalMaskFrozenScalarLedgerJan02

/-! Exact variable-history scalar ledger, source candidate pending strict replay. -/
noncomputable section
namespace Step17Source.Occupied.OriginalMaskedVariableScalarJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked.MeasuredOldOrdinaryHeld
open Step17Source.Occupied.Marked.VariableHistory
open Step17Source.Occupied.OriginalOneSitePrimitiveBridgeJan02
open Step17Source.Occupied.OriginalOneSiteGeneratedBanksJan02
open Step17Source.Occupied.OriginalMaskedOneSiteBanksJan02
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualCommonTreeGauge851
open XuGap.ActualPhysicalRowsBuild851
open XuGap.ActualOriginalMaskFrozenCommonFineJan02
open Paper.ActualAuthorGeneratedExteriorRead432 OriginalActualCompletePathMatrix948
open Step17Source.Occupied.OriginalMaskFrozenScalarLedgerJan02
open Step17Source.Occupied.OriginalMaskedVariableWickJan02
open Matrix
open scoped BigOperators

variable {N M:ℕ+}{Read:Type}
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
local notation "PS" => Paper.ActualAuthorGeneratedExteriorRead432.Slot M
local notation "FS" => Paper.ActualAuthorGeneratedExteriorRead432.Slot N

section RawUnit
variable {J:Type}[Fintype J][Nonempty J][DecidableEq J]
variable (S:ActualOldWilsonMeasuredSharedRowState432 N M Read J)
local notation "C" => S.source.measured.template.common
variable (meshes:ActualFlagshipBareRectangleMeshFamily432 C.gaugeStep)
variable (rawCoarse:Config M.val)(v:ActualPhysicalRowScalars)
variable (X3:ActualClassicalC3CoverKey432 M×ActualStationaryHChannel→Finset (Paper.Lattice M))
variable (X4:ActualClassicalC4CoverKey432 M×ActualStationaryHChannel→Finset (Paper.Lattice M))
variable (keepS:Finset (ActualOldOutputSclKey432 M))
variable (weightS:ActualOldOutputSclKey432 M→ℝ)(hwS:∀k,0≤weightS k)

section ActualMaskedContour
variable (tail:List ActualOrdinaryHistoryStep)(U V:Config N.val)(W:Config M.val)
variable (assigned:Finset (Link N.val))(F:CommonForest N.val)(d0:ℝ)(χ:ℝ→ℝ)(η K:ℝ)
variable (raw repaired assignment colRead incomingRead:Link N.val→List Read)
variable (coarse rawCoarseRead:Link M.val→List Read)
variable (Gin:ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
variable (Gout:ActualCountableColorPath (SpinSite M) (SpinSite M) Read)(z:ℂ)
local notation "L0"=>C.gaugeStep.L
local notation "A0"=>(ordinaryMaskedVariableBank N M C.gaugeStep tail U V W assigned F d0 χ
  C.cutF C.cutC η K C.a raw repaired assignment colRead incomingRead coarse Gin Gout z).contour
local notation "Aflat" => ordinaryMaskedVariableTrialFlatContour N M C.gaugeStep tail assigned F
  C.cutF C.cutC η K C.a raw repaired assignment colRead coarse Gin z
/-- This is the literal same-shape receipt for the generated actual/flat
contour banks; no alternate numerical flat comparator can be provided. -/
variable (shape:∀i,(A0.bank 0).Path i i≃(Aflat.bank 0).Path i i)
variable (keepLog:Finset (ActualPhysicalContourRootKey A0))
variable (σin:ℝ)(incIn:ActualStationaryAxisIncidence N)(Rin:ActualStationaryScalarTensor N)
variable (incOut:ActualStationaryAxisIncidence M)(Rout:ActualStationaryScalarTensor M)
variable (lo hi:ℝ)(keepRi:Finset (ActualFirstStationaryScalarRootKey incIn))
variable (keepJi:Finset (ActualFirstStationaryUnitRootKey N))
variable (keepRo:Finset (ActualFirstStationaryScalarRootKey incOut))
variable (keepJo:Finset (ActualFirstStationaryUnitRootKey M))
local notation "Iin" => correctedIncomingParentBank L0 U V W assigned F d0 χ
  C.cutF C.cutC C.gaugeHs σin incIn Rin C.a keepRi keepJi
local notation "Scl" => correctedRawSclBank S meshes rawCoarse v X3 X4 keepS weightS hwS

/-- Same actual corrected primitive bank, same actual raw state, same
previous and outgoing stationary tensors. Scalar numerical ledger
is fully specified by the native source expressions, not an
independent scalar bank or scalar read callback. -/
def correctedPhysicalMaskedVariableScalarBank : PathMatrix PS PS :=
  correctedPositiveScalarBank L0 W C.cutC (C.gaugeHs++[C.gaugeStep])
    C.row.σout incOut Rout C.a lo hi keepRo keepJo A0 Aflat shape keepLog Iin Scl

/-- Exact complete physical read for each actual scalar occurrence.
The raw coarse action gets its own literal raw physical registry;
incoming scalar reads the corrected Fsigma, and the relative contour
retains the same original path and paired flat labels. -/
def correctedPhysicalMaskedVariableScalarReads (i j:PS)
    (p:(correctedPhysicalMaskedVariableScalarBank S meshes rawCoarse v X3 X4 keepS weightS hwS
      tail U V W assigned F d0 χ η K raw repaired assignment colRead incomingRead coarse
      Gin Gout z shape keepLog σin incIn Rin incOut Rout lo hi
      keepRi keepJi keepRo keepJo).Path i j):List Read :=
  correctedPositiveScalarReads L0 W C.cutC (C.gaugeHs++[C.gaugeStep])
    C.row.σout incOut Rout C.a lo hi keepRo keepJo A0 Aflat shape keepLog Iin Scl
    (coarseReadOfOriginal M C.cutC coarse)
    (correctedIncomingParentReads L0 U V W assigned F d0 χ
      C.cutF C.cutC C.gaugeHs σin incIn Rin C.a keepRi keepJi raw repaired assignment coarse)
    (correctedRawSclReads S meshes rawCoarse v X3 X4 keepS weightS hwS rawCoarseRead)
    i j p

end ActualMaskedContour
end RawUnit
end Step17Source.Occupied.OriginalMaskedVariableScalarJan02
end
#print axioms Step17Source.Occupied.OriginalMaskedVariableScalarJan02.correctedPhysicalMaskedVariableScalarBank
#print axioms Step17Source.Occupied.OriginalMaskedVariableScalarJan02.correctedPhysicalMaskedVariableScalarReads
