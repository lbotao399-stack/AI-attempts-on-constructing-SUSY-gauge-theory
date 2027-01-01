import B7ActualOrdinaryCorrectedHeldWickVariableHistory432
import ActualStationaryGraphHav432
import ActualFirstStationaryLiftKey432

/-! Actual same-history ordinary previous stationary G1/G2 reentry.
The original previous standard coarse coordinates are NOT today's
centered fine coordinates. Their displacement is c=(L-1)/2,
so reindex both endpoint slots and physical read lookup exactly
once. No new tensor fit or physical law. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked.CorrectedOrdinaryPrior
open Step17Source.Occupied.Marked Step17Source.Occupied.Marked.VariableHistory
open Step17Source.Occupied.Marked.CorrectedOrdinary
open Step17Source.Occupied.Marked.CorrectedOrdinaryVariable
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairReferenceCell851
open Matrix
open scoped BigOperators Matrix
variable {N M:ℕ+}{Read:Type}

def priorCenterOffset (step:ActualOrdinaryHistoryStep):Paper.Lattice N :=
  fun _=>(((step.L-1)/2:ℕ):ZMod N.val)

def priorSpinSite (step:ActualOrdinaryHistoryStep)(i:SpinSite N):SpinSite N :=
  (i.1-priorCenterOffset (N:=N) step,i.2)

/-- Literal current centered fine vs previous standard coarse chart
shift. No independent inner AP or path winding change. -/
def priorCenteredField (cut:Paper.Lattice N)(V:Paper.GaugeField N):Paper.GaugeField N :=
  actualCenteredCoarseField N cut V

theorem priorCenteredField_eq
    (step:ActualOrdinaryHistoryStep)(cut:Paper.Lattice N)(V:Paper.GaugeField N)
    (e:Paper.Lattice N×Fin 4):
    priorCenteredField cut V e =
      actualCenteredFineField N step.L cut V (e.1+priorCenterOffset step,e.2):=by
  unfold priorCenteredField actualCenteredCoarseField actualCenteredFineField
  congr 1
  congr 1
  funext μ
  simp [priorCenterOffset,actualCenteredCoarseShift,actualCenteredFineShift]
  abel

/-- Physical read of one old standard-coordinate stored link equals
today's actual centered-fine physical read after translating by c. -/
theorem priorCenteredRead_eq
    (step:ActualOrdinaryHistoryStep)(cut:Paper.Lattice N)(e:Paper.Lattice N×Fin 4):
    actualCenteredCoarseRead N cut e =
      actualCenteredFineRead N step.L cut (e.1+priorCenterOffset step,e.2):=by
  unfold actualCenteredCoarseRead actualCenteredFineRead
  congr 1
  funext μ
  simp [priorCenterOffset,actualCenteredCoarseShift,actualCenteredFineShift]
  abel

/-- Relabel an already evaluated true stationary path bank, retaining
the true prior lifted displacement, old-cut AP phase already in its
coefficient and original physical reads. No second AP sign or field
translation. Root/endpoint lookup is the exact same old source. -/
def priorGraphToCurrentFine (step:ActualOrdinaryHistoryStep)
    (A:ActualCountableColorPath (SpinSite N) (SpinSite N) Read):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read where
  Path i j:=A.Path (priorSpinSite step i) (priorSpinSite step j)
  coeff i j p:=A.coeff (priorSpinSite step i) (priorSpinSite step j) p
  lift i j p:=A.lift (priorSpinSite step i) (priorSpinSite step j) p
  reads i j p:=A.reads (priorSpinSite step i) (priorSpinSite step j) p
  weight i j p:=A.weight (priorSpinSite step i) (priorSpinSite step j) p
  weight_nonneg _ _ _:=A.weight_nonneg _ _ _

/-- Actual previous G1+G2, using the previous genuine measured
curvature tensors and actual complete canonical lift/numbered
incidence key (not an arbitrary matrix), evaluated on the very
physical W of today's corrected pair, in its OWN old chart.
priorCut and old tensor source must be that same retained level;
geometry, support and numerical occurrence caps remain required. -/
def actualOrdinaryPriorMeasuredOnW
    (step:ActualOrdinaryHistoryStep)(cut:Paper.Lattice N)
    (inc:ActualStationaryAxisIncidence N)
    (G1:ActualStationaryGraphTensor N 1)(G2:ActualStationaryGraphTensor N 2)
    (W:Paper.GaugeField N)(readW:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read :=
  let V := priorCenteredField cut W
  let rc := readW ∘ actualCenteredCoarseRead N cut
  let pc := actualCenteredCoarseCut N cut
  let g1 := actualStationaryAveragedDegreeBank inc (ActualFirstStationaryLiftKey432 1 inc)
    (actualFirstStationaryLiftDecode432 inc) V pc G1 rc 1 a
  let g2 := actualStationaryAveragedDegreeBank inc (ActualFirstStationaryLiftKey432 2 inc)
    (actualFirstStationaryLiftDecode432 inc) V pc G2 rc 1 a
  priorGraphToCurrentFine step (g1.add g2)


variable {FineCell CoarseCell I R : Type}
  [Fintype I] [DecidableEq I] [Fintype R]
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
variable (A : ActualOrdinaryHeldPhysicalCoordinates N I R)

def wickCorrectedPriorMeasured
    (step:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep)(cutC:Paper.Lattice M)
    (U:Config M.val)(gf:Site N.val→SU2)(gc:Site M.val→SU2)
    (CF:CellComplex (n:=N.val)(Cell:=FineCell))
    (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
    (fitF:(A.used→ℝ)→FineCell→Site N.val→SU2)
    (fitC:CoarseCell→Site M.val→SU2)
    (aF aC d0:ℝ)(χ:ℝ→ℝ)(forest:ActualAuxiliaryForestPaths N.val)
    (η K a:ℝ)(readW readX readVs:(Paper.Lattice N×Fin 4)→List Read)
    (readC:(Paper.Lattice M×Fin 4)→List Read)
    (incIn:ActualStationaryAxisIncidence N)
    (G1in:ActualStationaryGraphTensor N 1)(G2in:ActualStationaryGraphTensor N 2)
    (wave:ℂ)(z:A.used→ℝ):ActualPhysicalWickPrimitiveBank N M Read :=
  let GinW := fun W => actualOrdinaryPriorMeasuredOnW step A.cut incIn G1in G2in
    (actualNativeFieldToPaper N A.cut W) readW a
  wickCorrectedVariableHistory A step tail cutC U gf gc CF CC fitF fitC aF aC d0 χ forest
    η K a readW readX readVs readC GinW wave z
def graphCorrectedMeasured
    (step:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep)(cutC:Paper.Lattice M)
    (U:Config M.val)(gf:Site N.val→SU2)(gc:Site M.val→SU2)
    (CF:CellComplex (n:=N.val)(Cell:=FineCell))
    (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
    (fitF:(A.used→ℝ)→FineCell→Site N.val→SU2)
    (fitC:CoarseCell→Site M.val→SU2)
    (aF aC d0:ℝ)(χ:ℝ→ℝ)(forest:ActualAuxiliaryForestPaths N.val)
    (η K a:ℝ)(readW readX:(Paper.Lattice N×Fin 4)→List Read)
    (readC:(Paper.Lattice M×Fin 4)→List Read)
    (incIn:ActualStationaryAxisIncidence N)
    (G1in:ActualStationaryGraphTensor N 1)(G2in:ActualStationaryGraphTensor N 2)
    (incOut:ActualStationaryAxisIncidence M)
    (G1out:ActualStationaryGraphTensor M 1)(G2out:ActualStationaryGraphTensor M 2)
    (wave:ℂ)(z:A.used→ℝ):ActualCountableColorPath (SpinSite M) (SpinSite M) Read :=
  let GinW := fun W => actualOrdinaryPriorMeasuredOnW step A.cut incIn G1in G2in
    (actualNativeFieldToPaper N A.cut W) readW a
  let p := A.correctedPair step.L U gf gc CF CC fitF fitC aF aC d0 χ forest z
  let fm := fun V => actualCenteredFineField N step.L A.cut (actualNativeFieldToPaper N A.cut V)
  let cm := actualCenteredCoarseField M cutC
    (actualNativeFieldToPaper M cutC p.original.Ustar)
  let fc := actualCenteredFineCut N step.L A.cut
  let cc := actualCenteredCoarseCut M cutC
  let fr := fun r => r ∘ actualCenteredFineRead N step.L A.cut
  let ro := readC ∘ actualCenteredCoarseRead M cutC
  let g1 := actualStationaryAveragedDegreeBank incOut (ActualFirstStationaryLiftKey432 1 incOut)
    (actualFirstStationaryLiftDecode432 incOut) cm cc G1out ro step.L a
  let g2 := actualStationaryAveragedDegreeBank incOut (ActualFirstStationaryLiftKey432 2 incOut)
    (actualFirstStationaryLiftDecode432 incOut) cm cc G2out ro step.L a
  actualHistoryOrdinaryGraph step tail (fm p.W) (fm p.original.Vcolumn) cm fc cc η K a
    (fr readW) (fr readX) ro (GinW p.W) (g1.add g2) wave

def contourCorrectedPriorMeasured
    (step:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep)(cutC:Paper.Lattice M)
    (U:Config M.val)(gf:Site N.val→SU2)(gc:Site M.val→SU2)
    (CF:CellComplex (n:=N.val)(Cell:=FineCell))
    (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
    (fitF:(A.used→ℝ)→FineCell→Site N.val→SU2)
    (fitC:CoarseCell→Site M.val→SU2)
    (aF aC d0:ℝ)(χ:ℝ→ℝ)(forest:ActualAuxiliaryForestPaths N.val)
    (η K a:ℝ)(readW readX:(Paper.Lattice N×Fin 4)→List Read)
    (readC:(Paper.Lattice M×Fin 4)→List Read)
    (incIn:ActualStationaryAxisIncidence N)
    (G1in:ActualStationaryGraphTensor N 1)(G2in:ActualStationaryGraphTensor N 2)
    (wave:ℂ)(z:A.used→ℝ):ActualRootContourPathFamily (SpinCompression N M) Read :=
  let GinW := fun W => actualOrdinaryPriorMeasuredOnW step A.cut incIn G1in G2in
    (actualNativeFieldToPaper N A.cut W) readW a
  let p := A.correctedPair step.L U gf gc CF CC fitF fitC aF aC d0 χ forest z
  let fm := fun V => actualCenteredFineField N step.L A.cut (actualNativeFieldToPaper N A.cut V)
  let cm := actualCenteredCoarseField M cutC
    (actualNativeFieldToPaper M cutC p.original.Ustar)
  let fc := actualCenteredFineCut N step.L A.cut
  let cc := actualCenteredCoarseCut M cutC
  let fr := fun r => r ∘ actualCenteredFineRead N step.L A.cut
  let ro := readC ∘ actualCenteredCoarseRead M cutC
  actualHistoryOrdinaryContour step tail (fm p.W) (fm p.original.Vcolumn) cm fc cc η K a
    (fr readW) (fr readX) ro (GinW p.W) wave

/-- Literal same actual gauge fold client. Current spin tail is the
reverse of the previous fine-to-coarse gauge step list. The same
current step is appended to that gauge list for the output metric.
No independent smoothing history. The physical ratio N=L*M remains
the actual selected source geometry. -/
def wickCorrectedPriorMeasuredFromGaugeFold
    (step:ActualOrdinaryHistoryStep)(gaugeIn:List ActualOrdinaryHistoryStep)(cutC:Paper.Lattice M)
    (U:Config M.val)(gf:Site N.val→SU2)(gc:Site M.val→SU2)
    (CF:CellComplex (n:=N.val)(Cell:=FineCell))
    (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
    (fitF:(A.used→ℝ)→FineCell→Site N.val→SU2)
    (fitC:CoarseCell→Site M.val→SU2)
    (aF aC d0:ℝ)(χ:ℝ→ℝ)(forest:ActualAuxiliaryForestPaths N.val)
    (η K a:ℝ)(readW readX readVs:(Paper.Lattice N×Fin 4)→List Read)
    (readC:(Paper.Lattice M×Fin 4)→List Read)
    (incIn:ActualStationaryAxisIncidence N)
    (G1in:ActualStationaryGraphTensor N 1)(G2in:ActualStationaryGraphTensor N 2)
    (wave:ℂ)(z:A.used→ℝ):ActualPhysicalWickPrimitiveBank N M Read :=
  wickCorrectedPriorMeasured A step gaugeIn.reverse cutC U gf gc CF CC fitF fitC
    aF aC d0 χ forest η K a readW readX readVs readC incIn G1in G2in wave z

def graphCorrectedMeasuredFromGaugeFold
    (step:ActualOrdinaryHistoryStep)(gaugeIn:List ActualOrdinaryHistoryStep)(cutC:Paper.Lattice M)
    (U:Config M.val)(gf:Site N.val→SU2)(gc:Site M.val→SU2)
    (CF:CellComplex (n:=N.val)(Cell:=FineCell))
    (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
    (fitF:(A.used→ℝ)→FineCell→Site N.val→SU2)
    (fitC:CoarseCell→Site M.val→SU2)
    (aF aC d0:ℝ)(χ:ℝ→ℝ)(forest:ActualAuxiliaryForestPaths N.val)
    (η K a:ℝ)(readW readX:(Paper.Lattice N×Fin 4)→List Read)
    (readC:(Paper.Lattice M×Fin 4)→List Read)
    (incIn:ActualStationaryAxisIncidence N)
    (G1in:ActualStationaryGraphTensor N 1)(G2in:ActualStationaryGraphTensor N 2)
    (incOut:ActualStationaryAxisIncidence M)
    (G1out:ActualStationaryGraphTensor M 1)(G2out:ActualStationaryGraphTensor M 2)
    (wave:ℂ)(z:A.used→ℝ):ActualCountableColorPath (SpinSite M) (SpinSite M) Read :=
  graphCorrectedMeasured A step gaugeIn.reverse cutC U gf gc CF CC fitF fitC
    aF aC d0 χ forest η K a readW readX readC incIn G1in G2in incOut G1out G2out wave z

def contourCorrectedPriorMeasuredFromGaugeFold
    (step:ActualOrdinaryHistoryStep)(gaugeIn:List ActualOrdinaryHistoryStep)(cutC:Paper.Lattice M)
    (U:Config M.val)(gf:Site N.val→SU2)(gc:Site M.val→SU2)
    (CF:CellComplex (n:=N.val)(Cell:=FineCell))
    (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
    (fitF:(A.used→ℝ)→FineCell→Site N.val→SU2)
    (fitC:CoarseCell→Site M.val→SU2)
    (aF aC d0:ℝ)(χ:ℝ→ℝ)(forest:ActualAuxiliaryForestPaths N.val)
    (η K a:ℝ)(readW readX:(Paper.Lattice N×Fin 4)→List Read)
    (readC:(Paper.Lattice M×Fin 4)→List Read)
    (incIn:ActualStationaryAxisIncidence N)
    (G1in:ActualStationaryGraphTensor N 1)(G2in:ActualStationaryGraphTensor N 2)
    (wave:ℂ)(z:A.used→ℝ):ActualRootContourPathFamily (SpinCompression N M) Read :=
  contourCorrectedPriorMeasured A step gaugeIn.reverse cutC U gf gc CF CC fitF fitC
    aF aC d0 χ forest η K a readW readX readC incIn G1in G2in wave z

end Step17Source.Occupied.Marked.CorrectedOrdinaryPrior

