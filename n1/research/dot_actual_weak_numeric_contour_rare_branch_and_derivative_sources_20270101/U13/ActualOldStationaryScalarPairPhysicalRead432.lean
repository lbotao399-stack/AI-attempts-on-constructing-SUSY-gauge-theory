import ActualOldCumulativeHybridScalarDifference432
import ActualOldStationaryDegreePathReadAgreement432

/-! Literal actual old measured scalar R/J numerical read
on the two original based curvature loops of each selected
physical H/translation key. The exact old unit Fourier
coefficient is fixed (not hard-two), and no numerical
comparison of the complete summed scalar is used.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Paper.ActualAuthorGeneratedExteriorRead432
open XuGap.ActualNativeCanonicalLiftPath851
open OriginalActualCompletePathMatrix948
open scoped BigOperators Matrix
noncomputable section
variable {N:ℕ+}{Read:Type}{agree:Read→Prop}
variable (U V:Paper.GaugeField N)
variable (r:ActualStationaryLink N→List Read)
variable (hr:∀e,(∀b∈r e,agree b)→U e=V e)

/-- Same actual per-label based curvature read, including
the actual oriented hit, winding case and sign. -/
theorem actualOldScalarBasedValuePhysicalRead432
    (u:Paper.Lattice N)(p:ActualStationaryBasedCurvature)(c:Fin 3)
    (h:∀b∈(actualStationaryBasedReads u p).flatMap r,agree b):
    actualStationaryBasedValue U u p c=actualStationaryBasedValue V u p c:=by
  have hLoop:=actualOccupiedPaperTransportReads432 U V u
    (actualStationaryBasedRoute N.val p) (actualReadFlatMapImp432 U V r hr _ h)
  unfold actualStationaryBasedValue
  rw [hLoop]

variable (inc:ActualStationaryAxisIncidence N)(B:ActualStationaryScalarTensor N)
def actualOldScalarMeasuredPairCompleteRead432(u:Paper.Lattice N)(p:ActualStationaryScalarKey inc u):List Read:=
  ((List.ofFn fun q:Fin 2=>actualStationaryBasedReads u (actualStationaryScalarHit inc u p q)).flatten).flatMap r

theorem actualOldScalarMeasuredPairPhysicalRead432
    (u:Paper.Lattice N)(p:ActualStationaryScalarKey inc u)
    (h:∀b∈actualOldScalarMeasuredPairCompleteRead432 r inc u p,agree b):
    actualStationaryScalarPairValue inc U B u p=
      actualStationaryScalarPairValue inc V B u p:=by
  unfold actualStationaryScalarPairValue
  apply Finset.sum_congr rfl
  intro c _
  apply congrArg (B u p.1 c * ·)
  apply Finset.prod_congr rfl
  intro q _
  apply actualOldScalarBasedValuePhysicalRead432 U V r hr
  intro b hb
  apply h
  unfold actualOldScalarMeasuredPairCompleteRead432
  obtain ⟨e,he,hb'⟩:=List.mem_flatMap.mp hb
  exact List.mem_flatMap.mpr ⟨e,List.mem_flatten.mpr
    ⟨actualStationaryBasedReads u (actualStationaryScalarHit inc u p q),
      List.mem_ofFn.mpr ⟨q,rfl⟩,he⟩,hb'⟩

def actualOldScalarUnitPairCompleteRead432(u:Paper.Lattice N)(p:ActualStationaryFirstUnitKey):List Read:=
  (actualStationaryBasedReads u (actualStationaryFirstUnitLeft p)++
    actualStationaryBasedReads u (actualStationaryFirstUnitRight p)).flatMap r

theorem actualOldScalarUnitPairPhysicalRead432
    (gaugeHs:List ActualOrdinaryHistoryStep)(σ:ℝ)(u:Paper.Lattice N)(p:ActualStationaryFirstUnitKey)
    (h:∀b∈actualOldScalarUnitPairCompleteRead432 r u p,agree b):
    actualOldStationaryHistoryUnitPairValue432 gaugeHs σ U u p=
      actualOldStationaryHistoryUnitPairValue432 gaugeHs σ V u p:=by
  unfold actualOldStationaryHistoryUnitPairValue432
  apply congrArg (_ * ·)
  apply Finset.sum_congr rfl
  intro c _
  apply congrArg₂ (·*·)
  · apply actualOldScalarBasedValuePhysicalRead432 U V r hr
    intro b hb
    obtain ⟨e,he,hb'⟩:=List.mem_flatMap.mp hb
    exact h b (List.mem_flatMap.mpr ⟨e,List.mem_append.mpr (Or.inl he),hb'⟩)
  · apply actualOldScalarBasedValuePhysicalRead432 U V r hr
    intro b hb
    obtain ⟨e,he,hb'⟩:=List.mem_flatMap.mp hb
    exact h b (List.mem_flatMap.mpr ⟨e,List.mem_append.mpr (Or.inr he),hb'⟩)

end Step17Source.Occupied.Marked
