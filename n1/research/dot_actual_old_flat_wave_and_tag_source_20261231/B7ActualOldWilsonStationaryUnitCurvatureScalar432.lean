import ActualOldCumulativeHybridScalarDifference432
import ActualOldOrdinaryCumulativeScalarReentry432
import B7ActualOrdinaryCorrectedStationaryScalarReentry432

/-! Direct actual corrected-W alternative client of the already
registered OLD single-grid unit curvature donor. Do NOT duplicate
its physical old diagonal metric, 1/2 Fourier coefficient or actual
H-averaged pair bank. Same physical previous chart, R/Iin and true
parent map; outgoing Jcl on actual current Ustar. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked.CorrectedOrdinaryPrior
open Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualCompletePathMatrix948
open XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeCanonicalLiftPath851
open Matrix
open scoped BigOperators Matrix
variable {N M:ℕ+}

/-- The actual OLD full ordinary plane-pair moment, for the complete
convergent Fourier reconstruction. It uses the existing native donor
(the finite selected keep is not used), not a second metric. -/
theorem actualOldStationaryHistoryUnitMoment
    (gaugeHs:List ActualOrdinaryHistoryStep)(σ:ℝ)(p q:ActualStationaryPlane)
    (hFourier:
      (∑' z:LiftVector,actualPhysicalFourierCoefficient
        (restrictActualRealMomentum (actualOldStationaryHistoryOutputMetric432 gaugeHs σ))
        z (actualStationaryPlaneHistFace p) (actualStationaryPlaneHistFace q))=
      (actualOldStationaryHistoryOutputMetric432 gaugeHs σ 0
        (actualStationaryPlaneHistFace p) (actualStationaryPlaneHistFace q)).re):
    (∑' z:LiftVector,actualOldStationaryHistoryUnitCoeff432 gaugeHs σ z p q)=
      if p=q then (1/2:ℝ) else 0:=by
  simp only [actualOldStationaryHistoryUnitCoeff432,tsum_mul_left,hFourier,
    actualOldStationaryHistoryOutputMetric_zero432]
  by_cases hp:p=q
  · subst q
    simp
  · have hne:actualStationaryPlaneHistFace p≠actualStationaryPlaneHistFace q:=
      fun h=>hp (actualStationaryPlaneHistFace_injective h)
    simp [Matrix.one_apply,hp,hne]

/-- Exact old previous measured scalar in its own old standard chart,
then parent map in the current physical fine chart. No hard2 metric. -/
def actualOldOrdinaryPriorMeasuredScalarOnW
    (step:ActualOrdinaryHistoryStep)(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
    (gaugeIn:List ActualOrdinaryHistoryStep)(σin:ℝ)
    (inc:ActualStationaryAxisIncidence N)(Rin:ActualStationaryScalarTensor N)
    (W:Paper.GaugeField N)(a:ℝ)
    (keepR:Finset (ActualFirstStationaryScalarRootKey inc))
    (keepJ:Finset (ActualFirstStationaryUnitRootKey N)):
    PathMatrix (Slot M) (Slot M) :=
  let oldW := priorCenteredField cutF W
  let Iin := actualOldStationaryScalarAveragedI432 inc Rin gaugeIn σin
    oldW cutF 1 a keepR keepJ
  actualOrdinaryScalarToParent Iin step.L cutF cutC

def actualOldOrdinaryCurrentMeasuredJcl
    (step:ActualOrdinaryHistoryStep)(cutC:Paper.Lattice M)
    (gaugeIn:List ActualOrdinaryHistoryStep)(σout:ℝ)
    (Ustar:Paper.GaugeField M)(a:ℝ)
    (keepJ:Finset (ActualFirstStationaryUnitRootKey M)):
    PathMatrix (Slot M) (Slot M) :=
  actualOldStationaryScalarAveragedJBank432 (gaugeIn++[step]) σout
    (actualCenteredCoarseField M cutC Ustar) cutC step.L a keepJ


end Step17Source.Occupied.Marked.CorrectedOrdinaryPrior
