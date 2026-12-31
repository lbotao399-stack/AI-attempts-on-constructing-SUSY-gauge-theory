import ActualStationaryGraphHav432
import ActualOldFirstPrimitivePathRelation432

/-! Literal actual stationary curvature coefficient read relation,
including every repeated axial hit and based loop, then the original
H-channel, color-Haar, AP restoration and prior endpoint reindex.
B is frozen actual measured numerical tensor, independent of held
gauge completion. No new physical draw or stationarity prescription. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open ActualCountablePathReadAgreement432
open Matrix
open scoped BigOperators
noncomputable section
variable {N:ℕ+}{Read:Type}{agree:Read→Prop}

theorem actualOldStationaryPeriodicDegreeReads432 {k:ℕ}
    (inc:ActualStationaryAxisIncidence N)
    (U V:Paper.GaugeField N)(B:ActualStationaryGraphTensor N k)
    (r:ActualStationaryLink N→List Read)
    (hr:∀e,(∀b∈r e,agree b)→U e=V e)
    {i j:SpinSite N}(p:ActualStationaryGraphDegreeKey N k inc i j)
    (hp:∀b∈actualStationaryGraphDegreeReads inc r p,agree b):
    actualStationaryPeriodicDegreeCoeff inc U B p=
      actualStationaryPeriodicDegreeCoeff inc V B p:=by
  have hEnd:=actualOccupiedPaperTransportReads432 U V i.1 p.endpoint
    (actualReadFlatMapImp432 U V r hr _
      (fun b hb=>hp b (by
        unfold actualStationaryGraphDegreeReads
        exact List.mem_append.mpr (Or.inl hb))))
  have hBased:∀q:Fin k,∀c:Fin 3,
      actualStationaryBasedValue U i.1 (actualStationarySelectedHit inc p q) c=
      actualStationaryBasedValue V i.1 (actualStationarySelectedHit inc p q) c:=by
    intro q c
    have hLoop:=actualOccupiedPaperTransportReads432 U V i.1
      (actualStationaryBasedRoute N.val (actualStationarySelectedHit inc p q))
      (actualReadFlatMapImp432 U V r hr _ (fun b hb=>by
        apply hp
        unfold actualStationaryGraphDegreeReads
        apply List.mem_append.mpr
        right
        rcases List.mem_flatMap.mp hb with ⟨e,he,hb⟩
        apply List.mem_flatMap.mpr
        refine ⟨e,?_,hb⟩
        apply List.mem_flatten.mpr
        exact ⟨actualStationaryBasedReads i.1 (actualStationarySelectedHit inc p q),
          List.mem_ofFn.mpr ⟨q,rfl⟩,he⟩))
    unfold actualStationaryBasedValue
    rw [hLoop]
  unfold actualStationaryPeriodicDegreeCoeff
  rw [hEnd]
  apply congrArg (fun A=>A*Paper.adjoint (actualOccupiedPaperTransport V i.1 p.endpoint))
  apply Finset.sum_congr rfl
  intro c _
  apply congrArg (fun u=>u • B i j p.endpoint p.arg c)
  exact Finset.prod_congr rfl (fun q _=>hBased q (c q))

def actualOldStationaryPeriodicDegreeAgreement432 {k:ℕ}
    (inc:ActualStationaryAxisIncidence N)
    (Key:SpinSite N→SpinSite N→Type)
    (decode:∀i j,Key i j→ActualStationaryGraphDegreeKey N k inc i j)
    (U V:Paper.GaugeField N)(B:ActualStationaryGraphTensor N k)
    (r:ActualStationaryLink N→List Read)(stride:ℕ)(a:ℝ)
    (hr:∀e,(∀b∈r e,agree b)→U e=V e):
    ActualCountablePathReadAgreement432
      (actualStationaryPeriodicDegreeBank inc Key decode U B r stride a)
      (actualStationaryPeriodicDegreeBank inc Key decode V B r stride a) agree where
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
  sameReads _ _ _:=rfl
  sameWeight _ _ _:=rfl
  coefficient i j p hp:=actualOldStationaryPeriodicDegreeReads432 inc U V B r hr (decode i j p) hp

namespace ActualCountablePathReadAgreement432
variable {A B:ActualCountableColorPath (SpinSite N) (SpinSite N) Read}

def stationaryRealityImage (H:ActualCountablePathReadAgreement432 A B agree):
    ActualCountablePathReadAgreement432 (actualStationarySpinRealityImage A)
      (actualStationarySpinRealityImage B) agree where
  shape i j:=Equiv.sigmaCongrRight fun s=>Equiv.sigmaCongrRight fun t=>H.shape (i.1,s) (j.1,t)
  sameLift i j p:=H.sameLift _ _ p.2.2
  sameReads i j p:=H.sameReads _ _ p.2.2
  sameWeight i j p:=H.sameWeight _ _ p.2.2
  coefficient i j p hp:=by
    simp only [actualStationarySpinRealityImage]
    rw [H.coefficient _ _ _ hp]

def stationaryReality (H:ActualCountablePathReadAgreement432 A B agree):
    ActualCountablePathReadAgreement432 (actualStationarySpinRealityAverage A)
      (actualStationarySpinRealityAverage B) agree:=
  (H.add H.stationaryRealityImage).scale (1/2:ℂ)

def stationarySpatial (H:ActualCountablePathReadAgreement432 A B agree)
    (h:ActualStationaryHChannel)(t:Paper.Lattice N):
    ActualCountablePathReadAgreement432 (actualStationarySpinSpatialPush h t A)
      (actualStationarySpinSpatialPush h t B) agree where
  shape i j:=Equiv.sigmaCongrRight fun s=>Equiv.sigmaCongrRight fun u=>
    H.shape (actualStationaryHSpatialInv h t i.1,s)
      (actualStationaryHSpatialInv h t j.1,u)
  sameLift i j p:=congrArg (actualStationaryHLift h) (H.sameLift _ _ p.2.2)
  sameReads i j p:=H.sameReads _ _ p.2.2
  sameWeight i j p:=H.sameWeight _ _ p.2.2
  coefficient i j p hp:=by
    simp only [actualStationarySpinSpatialPush]
    rw [H.coefficient _ _ _ hp]

def stationaryChannel (H:ActualCountablePathReadAgreement432 A B agree)
    (h:ActualStationaryHChannel)(t:Paper.Lattice N):
    ActualCountablePathReadAgreement432 (actualStationaryGraphChannelPush h t A)
      (actualStationaryGraphChannelPush h t B) agree:=by
  unfold actualStationaryGraphChannelPush
  by_cases hbad:actualStationaryHImproper h
  · simpa [hbad] using (H.stationaryReality.adj.scale (-1)).stationarySpatial h t
  · simpa [hbad] using H.stationaryReality.stationarySpatial h t

def stationaryRestoreAP (H:ActualCountablePathReadAgreement432 A B agree)
    (cut:Paper.Lattice N)(stride:ℕ):
    ActualCountablePathReadAgreement432 (actualStationaryRestoreAP A cut stride)
      (actualStationaryRestoreAP B cut stride) agree where
  shape:=H.shape
  sameLift:=H.sameLift
  sameReads:=H.sameReads
  sameWeight:=H.sameWeight
  coefficient i j p hp:=by
    simp only [actualStationaryRestoreAP]
    rw [H.coefficient _ _ _ hp,H.sameLift]

end ActualCountablePathReadAgreement432

def actualOldStationaryAveragedDegreeAgreement432 {k:ℕ}
    (inc:ActualStationaryAxisIncidence N)
    (Key:SpinSite N→SpinSite N→Type)
    (decode:∀i j,Key i j→ActualStationaryGraphDegreeKey N k inc i j)
    (U V:Paper.GaugeField N)(cut:Paper.Lattice N)(B:ActualStationaryGraphTensor N k)
    (r:ActualStationaryLink N→List Read)(stride:ℕ)(a:ℝ)
    (hr:∀e,(∀b∈r e,agree b)→U e=V e):
    ActualCountablePathReadAgreement432
      (actualStationaryAveragedDegreeBank inc Key decode U cut B r stride a)
      (actualStationaryAveragedDegreeBank inc Key decode V cut B r stride a) agree:=by
  let C:=actualStationaryGraphColorAverage B
  let F:=fun (W:Paper.GaugeField N) (t:Paper.Lattice N) (h:ActualStationaryHChannel)=>
    actualStationaryGraphChannelPush h t
      (actualStationaryPeriodicDegreeBank inc Key decode
        (actualStationaryHPullField h t W) C
        (r ∘ actualStationaryHPositiveRead h t) stride a)
  have H:∀t h,ActualCountablePathReadAgreement432 (F U t h) (F V t h) agree:=by
    intro t h
    apply stationaryChannel ?_ h t
    apply actualOldStationaryPeriodicDegreeAgreement432
    intro e he
    have hv:=hr (actualStationaryHPositiveRead h t e) he
    unfold actualStationaryHPullField
    rw [hv]
  unfold actualStationaryAveragedDegreeBank
  apply stationaryRestoreAP
  exact {
    shape:=fun i j=>Equiv.sigmaCongrRight fun t=>Equiv.sigmaCongrRight fun h=>(H t h).shape i j
    sameLift:=fun i j p=>(H p.1 p.2.1).sameLift i j p.2.2
    sameReads:=fun i j p=>(H p.1 p.2.1).sameReads i j p.2.2
    sameWeight:=fun i j p=>(H p.1 p.2.1).sameWeight i j p.2.2
    coefficient:=fun i j p hp=>congrArg _ ((H p.1 p.2.1).coefficient i j p.2.2 hp) }

end
end Step17Source.Occupied.Marked
