import B7ActualOldOrdinaryStationaryFullPhysicalJet432
import ActualOrdinaryStationaryMeasuredFromPhysical432
import B7ActualOldWilsonStationaryUnitCurvatureScalar432
import ActualOrdinaryCumulativeMeasuredTensor432
import B7ActualSameGaugeSpinHistoryConvention432

/-! Actual OLD Wilson-start ordinary measured stationary graph.
The physical template's literal predictor, tree, C3, spin history
and genuine prior stationary G are shared with the existing
ordinary source, but X0 is the true OLD uncut stationarity jet
from the old physical rows/ell, not hard-two. No numerical
hard-two graph or scalar data reused. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked.VariableHistory
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
variable {N M:ℕ+}{Read Key I:Type}
  [Fintype I][Nonempty I][DecidableEq I]

def actualOldStationaryAveragedScalarRootValue
    (gaugeHs:List ActualOrdinaryHistoryStep)(σ:ℝ)
    (inc:ActualStationaryAxisIncidence N)(B:ActualStationaryScalarTensor N)
    (uf:ℂ)(U:Paper.GaugeField N)(x:Paper.Lattice N):ℂ:=
  (∑ t:Paper.Lattice N,∑ h:ActualStationaryHChannel,
    let u:=actualStationaryHSpatialInv h t x
    let V:=actualStationaryHPullField h t U
    (∑ p:ActualStationaryScalarKey inc u,
      actualStationaryScalarPairValue inc V (actualStationaryScalarColorReality B) u p)-
      uf*∑' p:ActualStationaryFirstUnitKey,actualOldStationaryHistoryUnitPairValue432 gaugeHs σ V u p)/
    ((Fintype.card (Paper.Lattice N):ℂ)*(Fintype.card ActualStationaryHChannel:ℂ))

section OldRoutMeasurement
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
  (X0:FirstStationaryPotential M→Paper.GaugeField N)
  (W0:FirstStationaryPotential M→Paper.GaugeField M)
  (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
  (readX:(Paper.Lattice N×Fin 4)→List Read)
  (readC:(Paper.Lattice M×Fin 4)→List Read)
  (Gin:ActualOrdinaryStationaryData N)

def oldOrdinaryStationaryIncomingScalarAt
    (gaugeHs:List ActualOrdinaryHistoryStep)(σin:ℝ)
    (inc:ActualStationaryAxisIncidence N)(Rin:ActualStationaryScalarTensor N)
    (ufin:ℂ)(o:Paper.Lattice M)(B:FirstStationaryPotential M):ℂ :=
  let c:Paper.Lattice N:=fun _=>(((s.L-1)/2:ℕ):ZMod N.val)
  let oldX:Paper.GaugeField N:=fun e=>X0 B (e.1+c,e.2)
  ∑ u:Paper.Lattice N,if actualOrdinaryScalarParent s.L (u+c)=o then
    actualOldStationaryAveragedScalarRootValue gaugeHs σin inc Rin ufin oldX u
    else 0

/-- True ordinary R_out numerator tensor = curvature lift of
[I_in(X0(B))-ell(B)]_2. The first special stage has I_in=0, but a
later ordinary stage never deletes its inherited scalar. -/
def oldOrdinaryStationaryMeasuredRout2
    (gaugeHs:List ActualOrdinaryHistoryStep)(σin:ℝ)
    (inc:ActualStationaryAxisIncidence N)(Rin:ActualStationaryScalarTensor N)
    (ufin:ℂ)(lo hi:ℝ)
    (shape:∀B i,((ordinaryStationaryContour hs s X0 W0 cutF cutC η K a readX readC Gin 0).bank 0).Path i i ≃
      ((ordinaryStationaryContour hs s X0 W0 cutF cutC η K a readX readC Gin B).bank 0).Path i i)
    (flatShape:∀i,
      ((ordinaryStationaryContour hs s X0 W0 cutF cutC η K a readX readC Gin 0).bank 0).Path i i ≃
      ((ordinaryStationaryContourFlat hs s X0 cutF cutC η K a readX readC Gin).bank 0).Path i i):
    ActualStationaryScalarTensor M :=
  fun o es cs =>
    firstStationaryMarkedJet 2
      (oldOrdinaryStationaryIncomingScalarAt s X0 gaugeHs σin inc Rin ufin o) es cs +
    ordinaryStationaryMeasuredNegativeLog2 hs s X0 W0 cutF cutC η K a readX readC Gin
      lo hi shape flatShape o es cs


end OldRoutMeasurement

/-- The common field is structural: it contains the actual old
registered previous C3/Gin, true old gauge-step list, spin list,
selected predictor geometry, forest, cuts and numerical row
parameters. This structure is NOT an equality of numeric
hard2 and old templates, and does not supply the actual old
chart registration by itself. -/
structure ActualOldOrdinaryStationaryPhysicalTemplate
    (N M:ℕ+)(Read Key I:Type)[Fintype I][Nonempty I][DecidableEq I] where
  common:ActualOrdinaryStationaryPhysicalTemplate N M Read Key I
  spinHistory_eq:common.spinHs=actualSmoothHistoryFromGauge432 common.gaugeHs
  spinStep_eq:common.spinStep=actualSmoothStepFromGauge432 common.gaugeStep

namespace ActualOldOrdinaryStationaryPhysicalTemplate
variable (T:ActualOldOrdinaryStationaryPhysicalTemplate N M Read Key I)

def X0 (B:FirstStationaryPotential M):Paper.GaugeField N:=
  actualOldOrdinaryStationaryFineGermFromForest T.common.gaugeHs T.common.gaugeStep
    T.common.row T.common.data T.common.cutF T.common.forest T.common.priorC3 B

def W0 (_T:ActualOldOrdinaryStationaryPhysicalTemplate N M Read Key I)
    (B:FirstStationaryPotential M):Paper.GaugeField M:=
  actualOrdinaryStationaryCoarseGerm B

/-- Existing ordinary measured spin derivative bank on the actual
old stationary X0/W0, with actual previous Gin (not empty). -/
def measuredY1:ActualStationaryGraphTensor M 1:=
  ordinaryStationaryMeasuredY1 T.common.spinHs T.common.spinStep T.X0 T.W0
    T.common.spinCutF T.common.spinCutC T.common.η T.common.K T.common.a
    T.common.spinReadX T.common.spinReadC T.common.Gin (fun _ _ _=>Equiv.refl _)

def G1 (inc:ActualStationaryAxisIncidence M)(B:FirstStationaryPotential M):
    ActualCountableColorPath (SpinSite M) (SpinSite M) Read:=
  actualStationaryAveragedDegreeBank inc
    (ActualOrdinaryStationaryPhysicalTemplate.CanonicalGraphKey 1 inc)
    (ActualOrdinaryStationaryPhysicalTemplate.canonicalGraphDecode 1 inc)
    (T.W0 B) T.common.spinCutC T.measuredY1 T.common.spinReadC
    T.common.spinStep.L T.common.a

/-- G1 already averaged in the full varying H(B) current projection
before measuring second residual, exactly original ordinary source. -/
def measuredResidual2 (inc:ActualStationaryAxisIncidence M):
    ActualStationaryGraphTensor M 2:=
  ordinaryStationaryMeasuredResidual2 T.common.spinHs T.common.spinStep T.X0 T.W0
    T.common.spinCutF T.common.spinCutC T.common.η T.common.K T.common.a
    T.common.spinReadX T.common.spinReadC T.common.Gin (T.G1 inc)
    (fun _ _ _=>Equiv.refl _)

def measuredGraphData (inc:ActualStationaryAxisIncidence M):
    ActualOrdinaryStationaryData M:=
  ⟨inc,ActualOrdinaryStationaryPhysicalTemplate.CanonicalGraphKey 1 inc,
    ActualOrdinaryStationaryPhysicalTemplate.CanonicalGraphKey 2 inc,
    ActualOrdinaryStationaryPhysicalTemplate.canonicalGraphDecode 1 inc,
    ActualOrdinaryStationaryPhysicalTemplate.canonicalGraphDecode 2 inc,
    T.measuredY1,T.measuredResidual2 inc⟩

/-- Actual old scalar R_out includes the full inherited actual
I_in with the OLD metric moment, and the true negative relative
log on the SAME old stationary X0 and same prior Gin. No first
special stage scalar substitution. The measured prior tensor is
the genuine previous old fit. -/
def measuredRout2 (σin:ℝ)(incIn:ActualStationaryAxisIncidence N)
    (Rin:ActualStationaryScalarTensor N)(lo hi:ℝ):
    ActualStationaryScalarTensor M :=
  oldOrdinaryStationaryMeasuredRout2 T.common.spinHs T.common.spinStep T.X0 T.W0
    T.common.spinCutF T.common.spinCutC T.common.η T.common.K T.common.a
    T.common.spinReadX T.common.spinReadC T.common.Gin
    T.common.gaugeHs σin incIn Rin (actualStationaryMeasuredUf incIn Rin:ℂ) lo hi
    (fun _ _=>Equiv.refl _) (fun _=>Equiv.refl _)

def measuredUf (incOut:ActualStationaryAxisIncidence M)
    (σin:ℝ)(incIn:ActualStationaryAxisIncidence N)
    (Rin:ActualStationaryScalarTensor N)(lo hi:ℝ):ℝ :=
  actualStationaryMeasuredUf incOut (T.measuredRout2 σin incIn Rin lo hi)

end ActualOldOrdinaryStationaryPhysicalTemplate
end Step17Source.Occupied.Marked
