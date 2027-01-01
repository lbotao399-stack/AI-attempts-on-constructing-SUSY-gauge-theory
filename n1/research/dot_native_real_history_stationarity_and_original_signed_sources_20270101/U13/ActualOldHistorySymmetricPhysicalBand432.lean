import ActualOldHistoryPhysicalBand432
import ActualStationaryGraphHav432

/-! Original Integrand §2 authorized final full-kernel symmetry
and Hermitian averaging. The base fixed-order capped defect is
unchanged; average only AFTER the complete binomial sign.
P0/P1 and coarse H must all use this same chosen extension.
Actual physical transformed AP cut, predecessor reads, lifts,
and signed spin matrix endpoint sums retained. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
noncomputable section
variable {N:ℕ+}{Read:Type}

/-- Actual pullback seam cut. Negative orientation reads the
stored predecessor, hence indispensable extra minus one. -/
def actualOldSignedPhysicalPulledCut432(h:ActualStationaryHChannel)
    (t cut:Paper.Lattice N):Paper.Lattice N:=
  fun i=>if h.2 i then cut (h.1 i)-t (h.1 i)
    else t (h.1 i)-cut (h.1 i)-1

/-- Direct equivalence of local AP test, at the SAME physical
stored-link key read by the signed pulled field. No extra AP
factor needed in the transported-cut chart. -/
theorem actualOldSignedPhysicalPulledCutTest432(h:ActualStationaryHChannel)
    (t cut:Paper.Lattice N)(e:Paper.Lattice N×Fin 4):
    e.1 e.2=actualOldSignedPhysicalPulledCut432 h t cut e.2↔
      (actualStationaryHPositiveRead h t e).1 (actualStationaryHPositiveRead h t e).2=
      cut (actualStationaryHPositiveRead h t e).2:=by
  rcases e with ⟨x,i⟩
  by_cases hi:h.2 i
  · simp [actualOldSignedPhysicalPulledCut432,actualStationaryHPositiveRead,
      actualStationaryHSpatial,hi,sub_eq_iff_eq_add,add_comm]
  · simp [actualOldSignedPhysicalPulledCut432,actualStationaryHPositiveRead,
      actualStationaryHSpatial,hi,Paper.unitStep]
    constructor <;> intro hh <;> linear_combination -hh

/-- Literal existing base sign part. No separate E average,
same original two-route defect labels and complete powers. -/
def actualOldHistoryUnsymSignBank432(hs:List ActualSmoothOccupiedStep)
    (U:Paper.GaugeField N)(cut:Paper.Lattice N)(η K:ℝ)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=
  (actualOldHistoryBandTransportBank432 hs U cut readMap stride a).mul
    (ActualCountableColorPath.series actualBandBinomialCoefficient
      (actualOldHistoryBandErrorBank432 hs U cut η K readMap stride a).pow)

theorem actualOldHistoryUnsymProjectionRebind432(hs:List ActualSmoothOccupiedStep)
    (U:Paper.GaugeField N)(cut:Paper.Lattice N)(η K:ℝ)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    actualOldHistoryBandProjectionBank432 hs U cut η K readMap stride a=
      (ActualCountableColorPath.one.add
        (actualOldHistoryUnsymSignBank432 hs U cut η K readMap stride a)).scale (1/2):=rfl

def actualOldHistorySignedAxisParity432(h:ActualStationaryHChannel):ℂ:=
  if actualStationaryHImproper h then -1 else 1

/-- One true signed-axis final full sign summand. The actual
physical spin-spatial push reuses complete finite endpoint spin
sums and physical lift transform, NOT stationary GraphChannelPush
(the latter would take inappropriate improper adjoint of graph).
ReadMap is already pulled back to the original actual link keys. -/
def actualOldHistorySignedFullSignSummand432(hs:List ActualSmoothOccupiedStep)
    (U:Paper.GaugeField N)(cut:Paper.Lattice N)(η K:ℝ)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ)
    (h:ActualStationaryHChannel):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=
  let t:Paper.Lattice N:=0
  let B:=actualOldHistoryUnsymSignBank432 hs
    (actualStationaryHPullField h t U) (actualOldSignedPhysicalPulledCut432 h t cut) η K
    (readMap∘actualStationaryHPositiveRead h t) stride a
  (actualStationarySpinSpatialPush h t B).scale (actualOldHistorySignedAxisParity432 h)

theorem actualOldHistorySignedAxisCard432:
    Fintype.card ActualStationaryHChannel=384:=by
  simp [ActualStationaryHChannel,Fintype.card_perm,Fintype.card_fun]

/-- One actual finite group average of the resulting full sign.
Index h includes 24 unsigned permutations ×16 sign choices.
Every transformed geometric path and all endpoint finite
spin labels are retained; no cancellation-based filtering. -/
def actualOldHistoryAxisFullSignAverage432(hs:List ActualSmoothOccupiedStep)
    (U:Paper.GaugeField N)(cut:Paper.Lattice N)(η K:ℝ)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=
  let A:=actualOldHistorySignedFullSignSummand432 hs U cut η K readMap stride a
  { Path i j:=Σh:ActualStationaryHChannel,(A h).Path i j
    coeff i j p:=(1/(Fintype.card ActualStationaryHChannel:ℂ)) •
      (A p.1).coeff i j p.2
    lift i j p:=(A p.1).lift i j p.2
    reads i j p:=(A p.1).reads i j p.2
    weight i j p:=(A p.1).weight i j p.2
    weight_nonneg i j p:=(A p.1).weight_nonneg i j p.2 }

def actualOldHistoryHermitianFullSign432(hs:List ActualSmoothOccupiedStep)
    (U:Paper.GaugeField N)(cut:Paper.Lattice N)(η K:ℝ)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=
  let A:=actualOldHistoryAxisFullSignAverage432 hs U cut η K readMap stride a
  (A.add A.adj).scale (1/2)

def actualOldHistorySymmetricFullSign432(hs:List ActualSmoothOccupiedStep)
    (U:Paper.GaugeField N)(cut:Paper.Lattice N)(η K:ℝ)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=
  actualStationarySpinRealityAverage
    (actualOldHistoryHermitianFullSign432 hs U cut η K readMap stride a)

/-- Chosen actual complete original symmetric extension.
No assertion of offcap projection idempotence or equality to
the earlier unsym finite keep. Exact cap equality follows
from actual full sign symmetry and complete paired expansion. -/
def actualOldHistorySymmetricProjectionBank432(hs:List ActualSmoothOccupiedStep)
    (U:Paper.GaugeField N)(cut:Paper.Lattice N)(η K:ℝ)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)(a:ℝ):
    ActualCountableColorPath (SpinSite N) (SpinSite N) Read:=
  (ActualCountableColorPath.one.add
    (actualOldHistorySymmetricFullSign432 hs U cut η K readMap stride a)).scale (1/2)

end
end Step17Source.Occupied.Marked
