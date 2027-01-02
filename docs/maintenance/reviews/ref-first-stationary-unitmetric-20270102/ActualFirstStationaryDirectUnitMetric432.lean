import ActualFirstMeasuredScalarMoment432
import ActualOrdinaryPositiveRowsSymbol432
import OriginalActualPhysicalFlatSymbolEntry851
import ActualPhysicalSymbolCoverFourier432

/-! Original hard2+one-soft modified unit metric scalar, direct
literal ordered Fourier keys and true centered author anchor.
Not the old ordinary Wilson-initial metric. Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked.OlderReferenceFirst
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked.StationaryHav Step17Source.Occupied.Reindex
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open XuGap.ActualStationarySignedAxialIncidence432
open Paper.ActualAuthorGeneratedExteriorRead432
open scoped BigOperators Matrix
variable {M:ℕ+}

abbrev FirstDirectPlane := {p:Fin 4×Fin 4 // p.1<p.2}
def firstDirectPlaneFace (p:FirstDirectPlane):HistTwo :=
  ⟨{p.val.1,p.val.2},by simp [Finset.card_insert_of_notMem,p.property.ne]⟩

def firstDirectModifiedUnitMetric (step:ActualOrdinaryHistoryStep)(σ:ℝ):HistMomentum→Matrix HistTwo HistTwo ℂ :=
  actualModifiedH (actualDiagonalHistory [step]) σ

def firstDirectUnitCoeff (step:ActualOrdinaryHistoryStep)(σ:ℝ)(z:LiftVector)
    (p q:FirstDirectPlane):ℝ :=
  (1/2:ℝ)*actualPhysicalFourierCoefficient
    (restrictActualRealMomentum (firstDirectModifiedUnitMetric step σ))
    z (firstDirectPlaneFace p) (firstDirectPlaneFace q)

structure FirstDirectUnitKey where
  shift:LiftVector
  first:FirstDirectPlane
  second:FirstDirectPlane

def firstDirectUnitLeft (p:FirstDirectUnitKey):FirstStationaryBasedHit432 :=
  ⟨[],.face p.first.val.1 p.first.val.2,1⟩
def firstDirectUnitRight (p:FirstDirectUnitKey):FirstStationaryBasedHit432 :=
  ⟨canonicalRoute p.shift,.face p.second.val.1 p.second.val.2,1⟩

def firstDirectUnitPairValue (step:ActualOrdinaryHistoryStep)(σ:ℝ)
    (U:Paper.GaugeField M)(root:Paper.Lattice M)(p:FirstDirectUnitKey):ℂ :=
  (firstDirectUnitCoeff step σ p.shift p.first p.second:ℂ)*
    ∑ c:Fin 3,firstStationaryBasedPaper432 M U root (firstDirectUnitLeft p) c *
      firstStationaryBasedPaper432 M U root (firstDirectUnitRight p) c

abbrev FirstDirectUnitHKey (M:ℕ+) :=
  Paper.Lattice M × SignedChannel × Paper.Lattice M × FirstDirectUnitKey

def firstDirectUnitAuthorAnchor (cut:Paper.Lattice M)(p:FirstDirectUnitHKey M):Slot M :=
  slotEquiv M (physicalSpatial p.2.1 p.1 p.2.2.1+actualCenteredCoarseShift M cut,0,0)

def firstDirectUnitFullReads {Read:Type}
    (r:(Paper.Lattice M×Fin 4)→List Read)(p:FirstDirectUnitHKey M):List Read :=
  ((actualOccupiedPaperReadList p.2.2.1
    (firstStationaryBasedLoop432 M.val (firstDirectUnitLeft p.2.2.2)))++
    (actualOccupiedPaperReadList p.2.2.1
    (firstStationaryBasedLoop432 M.val (firstDirectUnitRight p.2.2.2))))
    .flatMap (r∘physicalPositiveRead p.2.1 p.1)

def firstDirectUnitAveragedJcl
    (step:ActualOrdinaryHistoryStep)(σ:ℝ)(Wstar:Paper.GaugeField M)
    (cut:Paper.Lattice M)(a:ℝ)(keep:Finset (FirstDirectUnitHKey M)):
    OriginalActualCompletePathMatrix948.PathMatrix (Slot M) (Slot M) where
  Path i j:={p:keep // i=j∧firstDirectUnitAuthorAnchor cut p.val=i}
  finite i j:=by classical infer_instance
  coef _ _ p:=
    let e:=p.val.val
    (1/((Fintype.card (Paper.Lattice M):ℂ)*(Fintype.card SignedChannel:ℂ))) *
    firstDirectUnitPairValue step σ
      (physicalPullback e.2.1 e.1 (actualCenteredCoarseField M cut Wstar))
      e.2.2.1 e.2.2.2
  weight _ _ p:=
    let k:=p.val.val.2.2.2
    Real.exp (a*step.L*((firstStationaryBasedLoop432 M.val (firstDirectUnitLeft k)).length+
      (firstStationaryBasedLoop432 M.val (firstDirectUnitRight k)).length))
  weight_nonneg _ _ _:=le_of_lt (Real.exp_pos _)

end Step17Source.Occupied.Marked.OlderReferenceFirst
