import ActualFirstVariableSameXBank432
import B7ActualFirstCorrectedSelectedHeldWickSource432
/-! First VARIABLE m physical roles, corrected distinct fields:
W compatible projection, X unchanged physical raw column, Vstar
independent physical incoming P1. Same exact actual variable m
Fourier and path sources; original fixed-kind two-field KT architecture.
Actual finite support/guard receipts and replay not included. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Paper.ActualAuthorGeneratedExteriorRead432
open XuGap.OriginalOccupiedBandBilinearPole851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualPhysicalFlatSymbolEntry851
open Matrix MeasureTheory
open scoped BigOperators Matrix
variable {N M:ℕ+}{Read:Type}
section FirstVariablePhysical
variable (L m:ℕ)(hL:0<L)
variable (W X:Paper.GaugeField N)(Ustar:Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (readW readX:(Paper.Lattice N×Fin 4)→List Read)
variable (readC:(Paper.Lattice M×Fin 4)→List Read)

def actualFirstVariableCorrectedPairProduct (z ζ:ℂ):
    ActualCompressionRawFlatPaths (Read:=Read) (SpinCompression N M) where
  raw:=actualCompressionProductBank
    (actualFirstVariableS L m X cutF a readX)
    (actualFirstColorP W cutF a readW) ActualCountableColorPath.one
    (actualFirstVariableH L m hL Ustar cutC η K a readC) z ζ
    (actualFirstVariableCompressionCorrectorBank L m hL ζ X cutF readX a)
  flat:=actualCompressionProductBank
    (actualFirstVariableS L m (fun _=>1) cutF a readX)
    (actualFirstColorP (fun _=>1) cutF a readW) ActualCountableColorPath.one
    (actualFirstVariableH L m hL (fun _=>1) cutC η K a readC) 0 ζ
    (actualFirstVariableCompressionCorrectorBank L m hL ζ (fun _=>1) cutF readX a)
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
def actualFirstVariableCorrectedResidual (z ζ:ℂ):=
  actualCompressionGroupedResidual
    (actualFirstVariableCorrectedPairProduct L m hL W X Ustar cutF cutC η K a readW readX readC z ζ)
    L X readX a
def actualFirstVariableCorrectedResolvent (z ζ:ℂ):=
  actualCompressionCountableInverse
    (actualFirstVariableCompressionCorrectorBank L m hL ζ X cutF readX a)
    (actualFirstVariableCorrectedResidual L m hL W X Ustar cutF cutC η K a readW readX readC z ζ)
def actualFirstVariableCorrectedKT (z:ℂ):=
  actualColorKT
    (actualFirstVariableS L m X cutF a readX)
    (actualFirstColorP W cutF a readW) ActualCountableColorPath.one
    (actualFirstVariableH L m hL Ustar cutC η K a readC)
    (actualFirstVariableCorrectedResolvent L m hL W X Ustar cutF cutC η K a readW readX readC z 0) z
def actualFirstVariableCorrectedGraph
    (Gout:ActualCountableColorPath (SpinSite M) (SpinSite M) Read)(z:ℂ):=
  let H:=actualFirstVariableH L m hL Ustar cutC η K a readC
  let H0:=actualFirstVariableH L m hL (fun _=>1) cutC η K a readC
  let raw:=actualColorOutputGraph (actualFirstVariableS L m X cutF a readX) H
    (actualColorStationaryC Gout H)
    (actualFirstVariableCorrectedKT L m hL W X Ustar cutF cutC η K a readW readX readC z) z
  let flat:=actualColorOutputGraph (actualFirstVariableS L m (fun _=>1) cutF a readX) H0
    (actualColorStationaryC (Gout.scale 0) H0)
    (actualFirstVariableCorrectedKT L m hL (fun _=>1) (fun _=>1) (fun _=>1) cutF cutC η K a readW readX readC 0) 0
  actualColorGroupedOutputGraph raw flat (fun _ _=>Equiv.refl _) L Ustar readC a
def actualFirstVariableCorrectedContour (z:ℂ):ActualRootContourPathFamily (SpinCompression N M) Read where
  bank ζ:=actualFirstVariableCorrectedResolvent L m hL W X Ustar cutF cutC η K a readW readX readC z ζ
  sameShape _ _ _:=Equiv.refl _
def actualFirstVariableCorrectedWickRaw (z:ℂ):ActualPhysicalWickPrimitiveBank N M Read:=
  actualBuildPhysicalWickPrimitives
    (actualFirstVariableS L m X cutF a readX) ActualCountableColorPath.one
    (actualFirstColorP W cutF a readW)
    (actualFirstVariableH L m hL Ustar cutC η K a readC)
    (actualFirstVariableCorrectedKT L m hL W X Ustar cutF cutC η K a readW readX readC z) z
end FirstVariablePhysical
section FirstVariableSharp
variable (L m:ℕ)(hL:0<L)(W X Vstar:Paper.GaugeField N)(Ustar:Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (readW readX readVs:(Paper.Lattice N×Fin 4)→List Read)
variable (readC:(Paper.Lattice M×Fin 4)→List Read)
def actualFirstVariableCorrectedSharpWickDistinctP1 (z:ℂ):ActualPhysicalWickPrimitiveBank N M Read:=
  let raw:=actualFirstVariableCorrectedWickRaw L m hL W X Ustar cutF cutC η K a readW readX readC z
  let flat:=actualFirstVariableCorrectedWickRaw L m hL (fun _=>1) (fun _=>1) (fun _=>1)
    cutF cutC η K a readW readX readC 0
  let ep:=actualGroupedEndDifference raw.Ep flat.Ep (fun _ _=>Equiv.refl _)
    (fun i=>actualSmoothRoot L i.1) X readX a
  let eh:=actualGroupedEndDifference raw.Eh flat.Eh (fun _ _=>Equiv.refl _)
    Prod.fst X readX a
  let P1:=actualFirstColorP Vstar cutF a readVs
  {raw with P:=P1, Pc:=ActualCountableColorPath.one.add (P1.scale (-1)),
    Ep:=(actualFirstVariableFreeParticleEndBank L m hL X cutF readX a).add ep,
    Eh:=(actualFirstVariableFreeHoleEndBank L m hL X cutF readX a).add eh}
end FirstVariableSharp

end Step17Source.Occupied.Marked

namespace Step17Source.Occupied.Marked.CorrectedVariableFirst
open Step17Source.Occupied.Marked
open Step17Source.Occupied.Marked.CorrectedPair Step17Source.Occupied.Marked.CorrectedFirst
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualRepairReferenceCell851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualCommonTreeGauge851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948
open OriginalActualThreeListArgumentMatrices948
open XuGap.ActualWickOrderedRecords851
open Matrix
open scoped BigOperators Matrix

variable {N M : ℕ+} {Read FineCell CoarseCell I R : Type}
  [Fintype I] [DecidableEq I] [Fintype R]
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
local instance : NeZero (N*2).val := ⟨(N*2).ne_zero⟩

variable (A : ActualFirstHeldPhysicalCoordinates N I R)

def firstWickVariableCorrected
    (L m:ℕ)(hL:0<L)(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
    (U:Config M.val)(gf:Site (N*2).val→SU2)(gc:Site M.val→SU2)
    (CF:CellComplex (n:=(N*2).val)(Cell:=FineCell))
    (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
    (fitF:(A.used→ℝ)→FineCell→Site (N*2).val→SU2)
    (fitC:CoarseCell→Site M.val→SU2)
    (aF aC d0:ℝ)(χ:ℝ→ℝ)(forest:ActualAuxiliaryForestPaths N.val)
    (η K a:ℝ)(readF readColumn readVs:(Paper.Lattice N×Fin 4)→List Read)
    (readC:(Paper.Lattice M×Fin 4)→List Read)(wave:ℂ)(z:A.used→ℝ):
    ActualPhysicalWickPrimitiveBank N M Read :=
  let pair := actualFirstCorrectedPair A L cutF U gf gc CF CC fitF fitC
    aF aC d0 χ forest z
  actualFirstVariableCorrectedSharpWickDistinctP1 L m hL
    (actualCenteredFineField N L cutF (actualNativeFieldToPaper N cutF pair.W))
    (actualCenteredFineField N L cutF
      (actualNativeFieldToPaper N cutF pair.original.Vcolumn))
    (actualCenteredFineField N L cutF
      (actualNativeFieldToPaper N cutF pair.original.Vstar))
    (actualCenteredCoarseField M cutC
      (actualNativeFieldToPaper M cutC pair.original.Ustar))
    (actualCenteredFineCut N L cutF) (actualCenteredCoarseCut M L cutC) η K a
    (readF ∘ actualCenteredFineRead N L cutF)
    (readColumn ∘ actualCenteredFineRead N L cutF)
    (readVs ∘ actualCenteredFineRead N L cutF)
    (readC ∘ actualCenteredCoarseRead M L cutC) wave

end Step17Source.Occupied.Marked.CorrectedVariableFirst
