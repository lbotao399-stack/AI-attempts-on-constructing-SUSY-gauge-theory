import ActualOldFirstPrimitivePathRelation432
import ActualStationaryGraphHav432
import ActualOrdinaryCumulativeHeldPhysical432

/-! Actual frozen outgoing stationary G1/G2 held read source.
The tensor B and actual axial hit labels remain frozen. The
complete transported curvature route (prefix, loop, reverse)
and endpoint path are retained before taking any abs. H/translation,
charge-reality and proper/improper images keep the real signed
stored predecessor map and never create new gauge draws. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open ActualCountablePathReadAgreement432
open scoped BigOperators Matrix
noncomputable section
variable {N:ℕ+}{Read:Type}{agree:Read→Prop}

theorem actualStationaryBasedValueReadEq432
    (U V:Paper.GaugeField N)(x:Paper.Lattice N)
    (c:ActualStationaryBasedCurvature)(a:Fin 3)
    (hr:∀e∈actualStationaryBasedReads x c,U e=V e):
    actualStationaryBasedValue U x c a=actualStationaryBasedValue V x c a:=by
  unfold actualStationaryBasedValue
  rw [actualOccupiedPaperTransportReads432 U V x _ hr]

def actualStationaryPeriodicDegreeReadAgreement432 {k:ℕ}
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
  coefficient i j p hp:=by
    let d:=decode i j p
    have hE:actualOccupiedPaperTransport U i.1 d.endpoint=
        actualOccupiedPaperTransport V i.1 d.endpoint:=
      actualOccupiedPaperTransportReads432 U V _ _
        (actualReadFlatMapImp432 U V r hr _ (fun b hb=>hp b (List.mem_append.mpr (Or.inl hb))))
    have hC:∀q:Fin k,∀c:Fin 3,actualStationaryBasedValue U i.1
        (actualStationarySelectedHit inc d q) c=
        actualStationaryBasedValue V i.1 (actualStationarySelectedHit inc d q) c:=by
      intro q c
      apply actualStationaryBasedValueReadEq432
      intro e he
      apply hr
      intro b hb
      apply hp
      apply List.mem_append.mpr
      right
      apply List.mem_flatMap.mpr
      refine ⟨e,?_,hb⟩
      apply List.mem_flatten.mpr
      exact ⟨_,List.mem_ofFn.mpr ⟨q,rfl⟩,he⟩
    simp only [actualStationaryPeriodicDegreeBank,actualStationaryPeriodicDegreeCoeff]
    rw [hE]
    congr 1
    apply Finset.sum_congr rfl
    intro c _
    congr 1
    apply Finset.prod_congr rfl
    intro q _
    exact hC q (c q)

theorem actualStationaryHPullReadEq432
    (h:ActualStationaryHChannel)(t:Paper.Lattice N)(U V:Paper.GaugeField N)
    (r:ActualStationaryLink N→List Read)
    (hr:∀e,(∀b∈r e,agree b)→U e=V e)
    (e:ActualStationaryLink N)
    (hp:∀b∈(r ∘ actualStationaryHPositiveRead h t) e,agree b):
    actualStationaryHPullField h t U e=actualStationaryHPullField h t V e:=by
  unfold actualStationaryHPullField
  rw [hr (actualStationaryHPositiveRead h t e) hp]

namespace ActualCountablePathReadAgreement432

def spinReality
    {A B:ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
    (h:ActualCountablePathReadAgreement432 A B agree):
    ActualCountablePathReadAgreement432
      (actualStationarySpinRealityImage A) (actualStationarySpinRealityImage B) agree where
  shape i j:=Equiv.sigmaCongrRight (fun s=>Equiv.sigmaCongrRight
    (fun t=>h.shape (i.1,s) (j.1,t)))
  sameLift i j p:=h.sameLift (i.1,p.1) (j.1,p.2.1) p.2.2
  sameReads i j p:=h.sameReads (i.1,p.1) (j.1,p.2.1) p.2.2
  sameWeight i j p:=h.sameWeight (i.1,p.1) (j.1,p.2.1) p.2.2
  coefficient i j p hp:=by
    simp only [actualStationarySpinRealityImage]
    rw [h.coefficient (i.1,p.1) (j.1,p.2.1) p.2.2 hp]

def spinSpatial
    {A B:ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
    (h:ActualCountablePathReadAgreement432 A B agree)
    (g:ActualStationaryHChannel)(t:Paper.Lattice N):
    ActualCountablePathReadAgreement432
      (actualStationarySpinSpatialPush g t A) (actualStationarySpinSpatialPush g t B) agree where
  shape i j:=Equiv.sigmaCongrRight (fun s=>Equiv.sigmaCongrRight
    (fun u=>h.shape (actualStationaryHSpatialInv g t i.1,s)
      (actualStationaryHSpatialInv g t j.1,u)))
  sameLift i j p:=congrArg (actualStationaryHLift g)
    (h.sameLift _ _ p.2.2)
  sameReads i j p:=h.sameReads _ _ p.2.2
  sameWeight i j p:=h.sameWeight _ _ p.2.2
  coefficient i j p hp:=by
    simp only [actualStationarySpinSpatialPush]
    rw [h.coefficient _ _ p.2.2 hp]

def channelPush
    {A B:ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
    (h:ActualCountablePathReadAgreement432 A B agree)
    (g:ActualStationaryHChannel)(t:Paper.Lattice N):
    ActualCountablePathReadAgreement432
      (actualStationaryGraphChannelPush g t A) (actualStationaryGraphChannelPush g t B) agree:=by
  unfold actualStationaryGraphChannelPush actualStationarySpinRealityAverage
  split
  · exact (((h.add h.spinReality).scale (1/2)).adj.scale (-1)).spinSpatial g t
  · exact ((h.add h.spinReality).scale (1/2)).spinSpatial g t

def restoreAP
    {A B:ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
    (h:ActualCountablePathReadAgreement432 A B agree)
    (cut:Paper.Lattice N)(stride:ℕ):
    ActualCountablePathReadAgreement432
      (actualStationaryRestoreAP A cut stride) (actualStationaryRestoreAP B cut stride) agree where
  shape:=h.shape
  sameLift:=h.sameLift
  sameReads:=h.sameReads
  sameWeight:=h.sameWeight
  coefficient i j p hp:=by
    simp only [actualStationaryRestoreAP]
    rw [h.sameLift,h.coefficient i j p hp]

end ActualCountablePathReadAgreement432

/-- Exact degree bank H/translation/color average. The normalized
color tensor itself is the same fixed Haar projection, evaluated
once as a numerical coefficient. Only actual held U varies. -/
def actualStationaryAveragedDegreeReadAgreement432 {k:ℕ}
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
  let H:=fun (t:Paper.Lattice N)(g:ActualStationaryHChannel)=>
    (actualStationaryPeriodicDegreeReadAgreement432 inc Key decode
      (actualStationaryHPullField g t U) (actualStationaryHPullField g t V) C
      (r ∘ actualStationaryHPositiveRead g t) stride a
      (actualStationaryHPullReadEq432 g t U V r hr)).channelPush g t
  unfold actualStationaryAveragedDegreeBank
  apply restoreAP
  exact {
    shape:=fun i j=>Equiv.sigmaCongrRight (fun t=>Equiv.sigmaCongrRight (fun g=>(H t g).shape i j))
    sameLift:=fun i j p=>(H p.1 p.2.1).sameLift i j p.2.2
    sameReads:=fun i j p=>(H p.1 p.2.1).sameReads i j p.2.2
    sameWeight:=fun i j p=>(H p.1 p.2.1).sameWeight i j p.2.2
    coefficient:=fun i j p hp=>congrArg (_ • ·) ((H p.1 p.2.1).coefficient i j p.2.2 hp) }

/-- Actual held outgoing Gout exactly the two stationary degrees.
No fitted field-dependent numerical coefficient is introduced. -/
def actualStationaryDataReadAgreement432
    (G:ActualOrdinaryStationaryData N)(U V:Paper.GaugeField N)
    (cut:Paper.Lattice N)(r:ActualStationaryLink N→List Read)(stride:ℕ)(a:ℝ)
    (hr:∀e,(∀b∈r e,agree b)→U e=V e):
    ActualCountablePathReadAgreement432
      (G.bank U cut r stride a) (G.bank V cut r stride a) agree:=
  (actualStationaryAveragedDegreeReadAgreement432 G.inc G.key1 G.decode1 U V cut G.G1
    r stride a hr).add
    (actualStationaryAveragedDegreeReadAgreement432 G.inc G.key2 G.decode2 U V cut G.G2
      r stride a hr)

end
end Step17Source.Occupied.Marked
