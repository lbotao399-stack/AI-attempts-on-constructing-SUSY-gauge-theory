import ActualOriginalMaskedOneSiteBanksJan02
import ActualOldCumulativeHybridScalarDifference432
import ActualStationaryScalarHav432
import B7ActualOldOutputRawUnitSclSelectedPath432

/-!
Corrected original positive scalar ledger. In the base exponent, I_in
is evaluated on the mask-frozen aligned compatible fine field Fsigma,
not the independent clipped raw column X. The actual regional scalar
changes must start at precisely that Fsigma. Raw Scl remains the actual
raw coarse field's direct/squared/C3/C4 generator. Pending native replay.
-/
noncomputable section
namespace Step17Source.Occupied.OriginalMaskFrozenScalarLedgerJan02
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
open Matrix
open scoped BigOperators

variable {N M:ℕ+}{Read:Type}
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
local notation "PS" => Paper.ActualAuthorGeneratedExteriorRead432.Slot M
local notation "FS" => Paper.ActualAuthorGeneratedExteriorRead432.Slot N


/-- Exact old-own scalar chart: current fine centered e+c and
previous standard centered coarse e are one physical stored
link, including arbitrary translated physical cut. -/
theorem correctedOldOwnScalarFieldEq (L:ℕ)(cutF:Paper.Lattice N)
    (Fσ:Config N.val)(e:Paper.Lattice N×Fin 4):
    centeredCoarseOfOriginal N cutF Fσ e=
      centeredFineOfOriginal N L cutF Fσ
        (e.1+(fun _=>(((L-1)/2:ℕ):ZMod N.val)),e.2) := by
  unfold centeredCoarseOfOriginal centeredFineOfOriginal actualCenteredCoarseField
    actualCenteredFineField
  congr 1
  congr 1
  funext μ
  simp [actualCenteredCoarseShift,actualCenteredFineShift]
  abel

theorem correctedOldOwnScalarReadEq (L:ℕ)(cutF:Paper.Lattice N)
    (reads:Link N.val→List Read)(e:Paper.Lattice N×Fin 4):
    coarseReadOfOriginal N cutF reads e=
      fineReadOfOriginal N L cutF reads
        (e.1+(fun _=>(((L-1)/2:ℕ):ZMod N.val)),e.2) := by
  unfold coarseReadOfOriginal fineReadOfOriginal actualCenteredCoarseRead actualCenteredFineRead
  congr 1
  congr 1
  funext μ
  simp [actualCenteredCoarseShift,actualCenteredFineShift]
  abel

/-- Previous actual R_in/J_in/unit moment, evaluated in its own
original one-site AP chart on the corrected Fsigma (not shifted
a second time through a new current centered chart). -/
def correctedIncomingFineBank (L:ℕ)(U V:Config N.val)(W:Config M.val)
    (assigned:Finset (Link N.val))(F:CommonForest N.val)(d0:ℝ)(χ:ℝ→ℝ)
    (cutF:Paper.Lattice N)(gaugeIn:List ActualOrdinaryHistoryStep)(σin:ℝ)
    (incIn:ActualStationaryAxisIncidence N)(Rin:ActualStationaryScalarTensor N)(a:ℝ)
    (keepRi:Finset (ActualFirstStationaryScalarRootKey incIn))
    (keepJi:Finset (ActualFirstStationaryUnitRootKey N)):PathMatrix FS FS :=
  actualOldStationaryScalarAveragedI432 incIn Rin gaugeIn σin
    (centeredCoarseOfOriginal N cutF (maskFrozenFine L W U V assigned F d0 χ))
    cutF 1 a keepRi keepJi

def correctedIncomingParentBank (L:ℕ)(U V:Config N.val)(W:Config M.val)
    (assigned:Finset (Link N.val))(F:CommonForest N.val)(d0:ℝ)(χ:ℝ→ℝ)
    (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
    (gaugeIn:List ActualOrdinaryHistoryStep)(σin:ℝ)
    (incIn:ActualStationaryAxisIncidence N)(Rin:ActualStationaryScalarTensor N)(a:ℝ)
    (keepRi:Finset (ActualFirstStationaryScalarRootKey incIn))
    (keepJi:Finset (ActualFirstStationaryUnitRootKey N)):PathMatrix PS PS :=
  actualOrdinaryScalarToParent
    (correctedIncomingFineBank L U V W assigned F d0 χ cutF
      gaugeIn σin incIn Rin a keepRi keepJi) L cutF cutC

theorem correctedIncomingTrace (L:ℕ)(U V:Config N.val)(W:Config M.val)
    (assigned:Finset (Link N.val))(F:CommonForest N.val)(d0:ℝ)(χ:ℝ→ℝ)
    (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
    (gaugeIn:List ActualOrdinaryHistoryStep)(σin:ℝ)
    (incIn:ActualStationaryAxisIncidence N)(Rin:ActualStationaryScalarTensor N)(a:ℝ)
    (keepRi:Finset (ActualFirstStationaryScalarRootKey incIn))
    (keepJi:Finset (ActualFirstStationaryUnitRootKey N)):
    Matrix.trace (signed (correctedIncomingParentBank L U V W assigned F d0 χ cutF cutC
      gaugeIn σin incIn Rin a keepRi keepJi)) =
    Matrix.trace (signed (correctedIncomingFineBank L U V W assigned F d0 χ cutF
      gaugeIn σin incIn Rin a keepRi keepJi)) := by
  unfold correctedIncomingParentBank
  exact actualOrdinaryScalarParentTrace _ _ _ _

/-- Actual complete previous scalar role reads, through the same
mask-frozen compatible field and actual physical correction buffers.
The parent routing keeps the original fine scalar root path. -/
def correctedIncomingParentReads (L:ℕ)(U V:Config N.val)(W:Config M.val)
    (assigned:Finset (Link N.val))(F:CommonForest N.val)(d0:ℝ)(χ:ℝ→ℝ)
    (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
    (gaugeIn:List ActualOrdinaryHistoryStep)(σin:ℝ)
    (incIn:ActualStationaryAxisIncidence N)(Rin:ActualStationaryScalarTensor N)(a:ℝ)
    (keepRi:Finset (ActualFirstStationaryScalarRootKey incIn))
    (keepJi:Finset (ActualFirstStationaryUnitRootKey N))
    (raw repaired assignment:Link N.val→List Read)(coarse:Link M.val→List Read)
    (i j:PS)
    (p:(correctedIncomingParentBank L U V W assigned F d0 χ cutF cutC
      gaugeIn σin incIn Rin a keepRi keepJi).Path i j):List Read :=
  actualOldStationaryScalarAveragedIReads432 incIn Rin gaugeIn σin
    (centeredCoarseOfOriginal N cutF (maskFrozenFine L W U V assigned F d0 χ))
    cutF 1 a keepRi keepJi
    (coarseReadOfOriginal N cutF (correctedFineRead N M L assigned F raw repaired assignment coarse))
    p.val.1 p.val.1 p.val.2

/-- Exact positive local scalar ledger with actual outgoing measured R/J
and the full selected common physical contour. Iin enters once with
minus sign; Scl here must be the genuine raw producer (next wrapper). -/
def correctedPositiveScalarBank
    (L:ℕ)(W:Config M.val)(cutC:Paper.Lattice M)
    (gaugeOut:List ActualOrdinaryHistoryStep)(σout:ℝ)
    (incOut:ActualStationaryAxisIncidence M)(Rout:ActualStationaryScalarTensor M)(a lo hi:ℝ)
    (keepRo:Finset (ActualFirstStationaryScalarRootKey incOut))
    (keepJo:Finset (ActualFirstStationaryUnitRootKey M))
    (A Aflat:ActualRootContourPathFamily (SpinCompression N M) Read)
    (shape:∀i,(A.bank 0).Path i i≃(Aflat.bank 0).Path i i)
    (keepLog:Finset (ActualPhysicalContourRootKey A))
    (Iin Scl:PathMatrix PS PS):PathMatrix PS PS :=
  let R := actualStationaryScalarAveragedRBank incOut Rout (centeredCoarseOfOriginal M cutC W)
    cutC L a keepRo
  let J := actualOldStationaryScalarAveragedJBank432 gaugeOut σout
    (centeredCoarseOfOriginal M cutC W) cutC L a keepJo
  let Log := actualPhysicalContourScalarFiniteBank A Aflat shape L cutC lo hi keepLog
  let uf:ℂ := (actualStationaryMeasuredUf incOut Rout : ℂ)
  addPath (actualStationaryPositiveScalarPath432 R J Log Scl uf) (scalePath (-1) Iin)

/-- Scalar comparison of the actual preceding corrected field chain.
The scalar factors commute and telescope, but the numerical per-region
root labels and both endpoint physical reads remain separately required
in the source. No independent scalar extraction per region. -/
theorem regional_scalar_telescope (I : ℕ→ℂ) (k:ℕ):
    (∑ j∈Finset.range k,I j-I (j+1))=I 0-I k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,ih]
    ring

theorem corrected_scalar_reentry (I : ℕ→ℂ)(k:ℕ)(Iout Log uf Scl:ℂ) :
    (Iout-I 0+Log+uf*Scl) +
      (∑ j∈Finset.range k,I j-I (j+1)) =
    Iout-I k+Log+uf*Scl := by
  rw [regional_scalar_telescope]
  ring

/-- Actual ordered corrected hybrid: the beginning field is Fsigma.
A region number changes a link to the original independently repaired
incoming Vstar only after that region has been processed. -/
def correctedRegionField {q:ℕ}(Fσ Vstar:Config N.val)
    (regionOf:Link N.val→Option (Fin q))(stage:ℕ):Config N.val :=
  fun e => match regionOf e with
    | none => Fσ e
    | some j => if j.val < stage then Vstar e else Fσ e

theorem correctedRegion_zero {q:ℕ}(Fσ Vstar:Config N.val)
    (regionOf:Link N.val→Option (Fin q)):
    correctedRegionField Fσ Vstar regionOf 0=Fσ := by
  funext e
  unfold correctedRegionField
  cases regionOf e <;> simp

theorem correctedRegion_final {q:ℕ}(Fσ Vstar:Config N.val)
    (regionOf:Link N.val→Option (Fin q))
    (h:∀e,regionOf e=none→Fσ e=Vstar e):
    correctedRegionField Fσ Vstar regionOf q=Vstar := by
  funext e
  unfold correctedRegionField
  cases hl:regionOf e with
  | none => exact h e hl
  | some j => simp [j.isLt]

/-- Each scalar in the ordered chain is generated from the actual
previous stationary R/J bank on the actual corrected hybrid. -/
def correctedRegionScalarBank {q:ℕ}(Fσ Vstar:Config N.val)
    (regionOf:Link N.val→Option (Fin q))(stage:ℕ)
    (cutF:Paper.Lattice N)(gaugeIn:List ActualOrdinaryHistoryStep)(σin:ℝ)
    (incIn:ActualStationaryAxisIncidence N)(Rin:ActualStationaryScalarTensor N)(a:ℝ)
    (keepRi:Finset (ActualFirstStationaryScalarRootKey incIn))
    (keepJi:Finset (ActualFirstStationaryUnitRootKey N)):PathMatrix FS FS :=
  actualOldStationaryScalarAveragedI432 incIn Rin gaugeIn σin
    (centeredCoarseOfOriginal N cutF (correctedRegionField Fσ Vstar regionOf stage))
    cutF 1 a keepRi keepJi

/-- Retain the original searched region query even on a negative
assignment. Do not reevaluate an omitted selected mask. -/
def correctedRegionLinkReads {q:ℕ}(regionOf:Link N.val→Option (Fin q))(stage:ℕ)
    (rF rV query:Link N.val→List Read)(e:Link N.val):List Read :=
  (match regionOf e with
    | none => rF e
    | some j => if j.val < stage then rV e else rF e) ++ query e

def correctedRegionScalarReads {q:ℕ}(Fσ Vstar:Config N.val)
    (regionOf:Link N.val→Option (Fin q))(stage:ℕ)
    (cutF:Paper.Lattice N)(gaugeIn:List ActualOrdinaryHistoryStep)(σin:ℝ)
    (incIn:ActualStationaryAxisIncidence N)(Rin:ActualStationaryScalarTensor N)(a:ℝ)
    (keepRi:Finset (ActualFirstStationaryScalarRootKey incIn))
    (keepJi:Finset (ActualFirstStationaryUnitRootKey N))
    (rF rV query:Link N.val→List Read)(i j:FS)
    (p:(correctedRegionScalarBank Fσ Vstar regionOf stage cutF gaugeIn σin
      incIn Rin a keepRi keepJi).Path i j):List Read :=
  actualOldStationaryScalarAveragedIReads432 incIn Rin gaugeIn σin
    (centeredCoarseOfOriginal N cutF (correctedRegionField Fσ Vstar regionOf stage))
    cutF 1 a keepRi keepJi
    (coarseReadOfOriginal N cutF (correctedRegionLinkReads regionOf stage rF rV query)) i j p

/-- The original same fixed diagonal source path at every region,
not the difference of separately grouped unsigned scalars. -/
def correctedRegionScalarDifference {q:ℕ}(Fσ Vstar:Config N.val)
    (regionOf:Link N.val→Option (Fin q))(j:ℕ)
    (cutF:Paper.Lattice N)(gaugeIn:List ActualOrdinaryHistoryStep)(σin:ℝ)
    (incIn:ActualStationaryAxisIncidence N)(Rin:ActualStationaryScalarTensor N)(a:ℝ)
    (keepRi:Finset (ActualFirstStationaryScalarRootKey incIn))
    (keepJi:Finset (ActualFirstStationaryUnitRootKey N))(i:FS)
    (p:(correctedRegionScalarBank Fσ Vstar regionOf (j+1) cutF gaugeIn σin
      incIn Rin a keepRi keepJi).Path i i)):ℂ :=
  (correctedRegionScalarBank Fσ Vstar regionOf j cutF gaugeIn σin
    incIn Rin a keepRi keepJi).coef i i p -
  (correctedRegionScalarBank Fσ Vstar regionOf (j+1) cutF gaugeIn σin
    incIn Rin a keepRi keepJi).coef i i p

def correctedRegionScalarDifferenceReads {q:ℕ}(Fσ Vstar:Config N.val)
    (regionOf:Link N.val→Option (Fin q))(j:ℕ)
    (cutF:Paper.Lattice N)(gaugeIn:List ActualOrdinaryHistoryStep)(σin:ℝ)
    (incIn:ActualStationaryAxisIncidence N)(Rin:ActualStationaryScalarTensor N)(a:ℝ)
    (keepRi:Finset (ActualFirstStationaryScalarRootKey incIn))
    (keepJi:Finset (ActualFirstStationaryUnitRootKey N))
    (rF rV query:Link N.val→List Read)(i:FS)
    (p:(correctedRegionScalarBank Fσ Vstar regionOf (j+1) cutF gaugeIn σin
      incIn Rin a keepRi keepJi).Path i i)):List Read :=
  correctedRegionScalarReads Fσ Vstar regionOf j cutF gaugeIn σin
    incIn Rin a keepRi keepJi rF rV query i i p ++
  correctedRegionScalarReads Fσ Vstar regionOf (j+1) cutF gaugeIn σin
    incIn Rin a keepRi keepJi rF rV query i i p

theorem correctedRegionScalarPathTelescope {q:ℕ}(Fσ Vstar:Config N.val)
    (regionOf:Link N.val→Option (Fin q))
    (cutF:Paper.Lattice N)(gaugeIn:List ActualOrdinaryHistoryStep)(σin:ℝ)
    (incIn:ActualStationaryAxisIncidence N)(Rin:ActualStationaryScalarTensor N)(a:ℝ)
    (keepRi:Finset (ActualFirstStationaryScalarRootKey incIn))
    (keepJi:Finset (ActualFirstStationaryUnitRootKey N))(i:FS)
    (p:(correctedRegionScalarBank Fσ Vstar regionOf 0 cutF gaugeIn σin
      incIn Rin a keepRi keepJi).Path i i)):
    (∑ j∈Finset.range q,correctedRegionScalarDifference Fσ Vstar regionOf j cutF gaugeIn σin
      incIn Rin a keepRi keepJi i p) =
    (correctedRegionScalarBank Fσ Vstar regionOf 0 cutF gaugeIn σin
      incIn Rin a keepRi keepJi).coef i i p -
    (correctedRegionScalarBank Fσ Vstar regionOf q cutF gaugeIn σin
      incIn Rin a keepRi keepJi).coef i i p := by
  exact regional_scalar_telescope
    (fun j=>(correctedRegionScalarBank Fσ Vstar regionOf j cutF gaugeIn σin
      incIn Rin a keepRi keepJi).coef i i p) q

/-- Complete literal per-path scalar source read, keeping actual I/R/J,
compression relative log, raw Scl, and negative incoming paths distinct.
The flat relative contour is the paired same-shape source. -/
def correctedPositiveScalarReads
    (L:ℕ)(W:Config M.val)(cutC:Paper.Lattice M)
    (gaugeOut:List ActualOrdinaryHistoryStep)(σout:ℝ)
    (incOut:ActualStationaryAxisIncidence M)(Rout:ActualStationaryScalarTensor M)(a lo hi:ℝ)
    (keepRo:Finset (ActualFirstStationaryScalarRootKey incOut))
    (keepJo:Finset (ActualFirstStationaryUnitRootKey M))
    (A Aflat:ActualRootContourPathFamily (SpinCompression N M) Read)
    (shape:∀i,(A.bank 0).Path i i≃(Aflat.bank 0).Path i i)
    (keepLog:Finset (ActualPhysicalContourRootKey A))
    (Iin Scl:PathMatrix PS PS)
    (rW:ActualStationaryLink M→List Read)
    (rI:∀i j,Iin.Path i j→List Read)(rCl:∀i j,Scl.Path i j→List Read)
    (i j:PS)
    (p:(correctedPositiveScalarBank L W cutC gaugeOut σout incOut Rout a lo hi
      keepRo keepJo A Aflat shape keepLog Iin Scl).Path i j)):List Read :=
  match p with
  | .inl (.inl (.inl (.inl k)))=>actualStationaryScalarHRead incOut keepRo rW k.val
  | .inl (.inl (.inl (.inr k)))=>actualStationaryUnitHRead keepJo rW k.val
  | .inl (.inl (.inr k))=>
      (A.bank 0).reads k.val.val.1 k.val.val.1 k.val.val.2 ++
      (Aflat.bank 0).reads k.val.val.1 k.val.val.1 (shape k.val.val.1 k.val.val.2)
  | .inl (.inr k)=>rCl i j k
  | .inr k=>rI i j k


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

/-- Literal actual current original raw unit action. Every scalar
label is a native direct/pair/C3/C4 key of the original measured
Wilson history, evaluated on rawCoarse, not repaired W. -/
def correctedRawSclBank : PathMatrix PS PS :=
  actualOldOutputSclSelectedPath432 S meshes rawCoarse v X3 X4 keepS weightS hwS

def correctedRawSclReads (rawRead:Link M.val→List Read)(i j:PS)
    (p:(correctedRawSclBank S meshes rawCoarse v X3 X4 keepS weightS hwS).Path i j):List Read :=
  actualOldOutputSclSelectedReads432 S meshes rawCoarse v X3 X4 keepS weightS hwS
    rawRead i j p

/-- The actual outgoing gauge unit kernel is the old chronological
gauge history with this same current physical step appended. -/
theorem correctedOldGaugeHistoryAppend :
    actualOldDiagonalHistory432 (C.gaugeHs ++ [C.gaugeStep]) =
      actualOrdinaryPoleStep (actualOldDiagonalHistory432 C.gaugeHs) C.gaugeStep := by
  simp [actualOldDiagonalHistory432,List.foldl_append]
/-- Direct previous and outgoing stationary ledger on the actual shared
gauge state. The previous scalar is computed on Fsigma; the raw unit
action is computed from the current shared state, not supplied.
A,Aflat are the actual masked one-site bank's paired contour families;
their native construction is the same original role source. -/
def correctedPhysicalScalarBank
    (U V:Config N.val)(W:Config M.val)(assigned:Finset (Link N.val))
    (F:CommonForest N.val)(d0:ℝ)(χ:ℝ→ℝ)
    (σin:ℝ)(incIn:ActualStationaryAxisIncidence N)(Rin:ActualStationaryScalarTensor N)
    (incOut:ActualStationaryAxisIncidence M)(Rout:ActualStationaryScalarTensor M)
    (lo hi:ℝ)(keepRi:Finset (ActualFirstStationaryScalarRootKey incIn))
    (keepJi:Finset (ActualFirstStationaryUnitRootKey N))
    (keepRo:Finset (ActualFirstStationaryScalarRootKey incOut))
    (keepJo:Finset (ActualFirstStationaryUnitRootKey M))
    (A Aflat:ActualRootContourPathFamily (SpinCompression N M) Read)
    (shape:∀i,(A.bank 0).Path i i≃(Aflat.bank 0).Path i i)
    (keepLog:Finset (ActualPhysicalContourRootKey A)):PathMatrix PS PS :=
  let Iin:=correctedIncomingParentBank C.gaugeStep.L U V W assigned F d0 χ
    C.cutF C.cutC C.gaugeHs σin incIn Rin C.a keepRi keepJi
  let Scl:=correctedRawSclBank S meshes rawCoarse v X3 X4 keepS weightS hwS
  correctedPositiveScalarBank C.gaugeStep.L W C.cutC
    (C.gaugeHs ++ [C.gaugeStep]) C.row.σout incOut Rout C.a lo hi
    keepRo keepJo A Aflat shape keepLog Iin Scl

section ActualMaskedContour
variable (W0:ℕ)(hW:0<W0)(U V:Config N.val)(W:Config M.val)
variable (assigned:Finset (Link N.val))(F:CommonForest N.val)(d0:ℝ)(χ:ℝ→ℝ)(η K:ℝ)
variable (raw repaired assignment colRead:Link N.val→List Read)
variable (coarse rawCoarseRead:Link M.val→List Read)
variable (Gin:ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
variable (Gout:ActualCountableColorPath (SpinSite M) (SpinSite M) Read)(z:ℂ)
local notation "L0"=>C.gaugeStep.L
local notation "hL0"=>C.gaugeStep.hL
local notation "A0"=>(maskedOrdinaryOneSiteBank N M W0 L0 hW hL0 U V W assigned F d0 χ
  C.cutF C.cutC η K C.a raw repaired assignment colRead coarse Gin Gout z).contour
local notation "Aflat" => maskedOrdinaryFlatContour N M W0 L0 hW hL0 assigned F
  C.cutF C.cutC η K C.a raw repaired assignment colRead coarse Gin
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
def correctedPhysicalMaskedScalarBank : PathMatrix PS PS :=
  correctedPositiveScalarBank L0 W C.cutC (C.gaugeHs++[C.gaugeStep])
    C.row.σout incOut Rout C.a lo hi keepRo keepJo A0 Aflat shape keepLog Iin Scl

/-- Exact complete physical read for each actual scalar occurrence.
The raw coarse action gets its own literal raw physical registry;
incoming scalar reads the corrected Fsigma, and the relative contour
retains the same original path and paired flat labels. -/
def correctedPhysicalMaskedScalarReads (i j:PS)
    (p:(correctedPhysicalMaskedScalarBank S meshes rawCoarse v X3 X4 keepS weightS hwS
      W0 hW U V W assigned F d0 χ η K raw repaired assignment colRead coarse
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

end Step17Source.Occupied.OriginalMaskFrozenScalarLedgerJan02
end
#print axioms Step17Source.Occupied.OriginalMaskFrozenScalarLedgerJan02.correctedIncomingTrace
#print axioms Step17Source.Occupied.OriginalMaskFrozenScalarLedgerJan02.regional_scalar_telescope
#print axioms Step17Source.Occupied.OriginalMaskFrozenScalarLedgerJan02.corrected_scalar_reentry

#print axioms Step17Source.Occupied.OriginalMaskFrozenScalarLedgerJan02.correctedRegion_zero
#print axioms Step17Source.Occupied.OriginalMaskFrozenScalarLedgerJan02.correctedRegion_final
#print axioms Step17Source.Occupied.OriginalMaskFrozenScalarLedgerJan02.correctedRegionScalarPathTelescope
#print axioms Step17Source.Occupied.OriginalMaskFrozenScalarLedgerJan02.correctedOldGaugeHistoryAppend

#print axioms Step17Source.Occupied.OriginalMaskFrozenScalarLedgerJan02.correctedPhysicalMaskedScalarBank
#print axioms Step17Source.Occupied.OriginalMaskFrozenScalarLedgerJan02.correctedPhysicalMaskedScalarReads

#print axioms Step17Source.Occupied.OriginalMaskFrozenScalarLedgerJan02.correctedOldOwnScalarFieldEq
#print axioms Step17Source.Occupied.OriginalMaskFrozenScalarLedgerJan02.correctedOldOwnScalarReadEq
