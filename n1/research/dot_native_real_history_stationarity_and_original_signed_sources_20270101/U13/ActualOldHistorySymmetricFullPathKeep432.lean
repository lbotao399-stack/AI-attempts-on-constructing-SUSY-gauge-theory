import ActualOldHistorySymmetricPhysicalBandLiftIso432

/-! A genuine finite keep on the chosen original final symmetry
extension. One fixed base path keep, then complete signed-axis
tag roster and both finite endpoint spin sums. Hermitian and
charge-reality choices likewise kept whole. Not equality to
an earlier unsym truncation. Source-only. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix
noncomputable section
variable {N:ℕ+}{Read:Type}
variable (hs:List ActualSmoothOccupiedStep)(U V:Paper.GaugeField N)
variable (cutU cutV:Paper.Lattice N)(η K a:ℝ)
variable (rU rV:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)

/-- Shape independent of AP cut as well as numerical field.
The actual AP value changes, not the structural route/lift. -/
def actualOldHistoryUnsymSignAcrossCutIso432:
    ActualOldColorPathLiftIso432
      (actualOldHistoryUnsymSignBank432 hs U cutU η K rU stride a)
      (actualOldHistoryUnsymSignBank432 hs V cutV η K rV stride a):=
  let T:ActualOldColorPathLiftIso432
      (actualOldHistoryBandTransportBank432 hs U cutU rU stride a)
      (actualOldHistoryBandTransportBank432 hs V cutV rV stride a):=
    ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
  let E:ActualOldColorPathLiftIso432
      (actualOldHistoryBandErrorBank432 hs U cutU η K rU stride a)
      (actualOldHistoryBandErrorBank432 hs V cutV η K rV stride a):=
    ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
  T.mul (ActualOldColorPathLiftIso432.series E.pow actualBandBinomialCoefficient actualBandBinomialCoefficient)

variable (keep:∀i j,Finset ((actualOldHistoryUnsymSignBank432 hs U cutU η K rU stride a).Path i j))

/-- Every signed channel evaluates the SAME base finite path
selection on its own literally pulled field and cut, with
the original complete spin input/output labels. -/
def actualOldHistorySignedSummandKeep432(h:ActualStationaryHChannel)(i j:SpinSite N):
    Finset ((actualOldHistorySignedFullSignSummand432 hs V cutV η K rV stride a h).Path i j):=by
  classical
  let t:Paper.Lattice N:=0
  let iso:=actualOldHistoryUnsymSignAcrossCutIso432 hs U
    (actualStationaryHPullField h t V) cutU (actualOldSignedPhysicalPulledCut432 h t cutV)
    η K a rU (rV∘actualStationaryHPositiveRead h t) stride
  exact (Finset.univ:Finset (Fin 4)).sigma fun s=>
    (Finset.univ:Finset (Fin 4)).sigma fun t0=>
      (keep (actualStationaryHSpatialInv h t i.1,s) (actualStationaryHSpatialInv h t j.1,t0)).map
        (iso.shape _ _).toEmbedding

def actualOldHistoryAxisFullSignKeep432(i j:SpinSite N):
    Finset ((actualOldHistoryAxisFullSignAverage432 hs V cutV η K rV stride a).Path i j):=
  (Finset.univ:Finset ActualStationaryHChannel).sigma fun h=>
    actualOldHistorySignedSummandKeep432 hs U V cutU cutV η K a rU rV stride keep h i j

def actualOldHistoryHermitianFullSignKeep432(i j:SpinSite N):
    Finset ((actualOldHistoryHermitianFullSign432 hs V cutV η K rV stride a).Path i j):=
  (actualOldHistoryAxisFullSignKeep432 hs U V cutU cutV η K a rU rV stride keep i j).disjSum
    (actualOldHistoryAxisFullSignKeep432 hs U V cutU cutV η K a rU rV stride keep j i)

def actualOldHistorySymmetricFullSignKeep432(i j:SpinSite N):
    Finset ((actualOldHistorySymmetricFullSign432 hs V cutV η K rV stride a).Path i j):=
  (actualOldHistoryHermitianFullSignKeep432 hs U V cutU cutV η K a rU rV stride keep i j).disjSum
    ((Finset.univ:Finset (Fin 4)).sigma fun s=>
      (Finset.univ:Finset (Fin 4)).sigma fun t=>
        actualOldHistoryHermitianFullSignKeep432 hs U V cutU cutV η K a rU rV stride keep
          (i.1,s) (j.1,t))

def actualOldHistorySymmetricProjectionKeep432(i j:SpinSite N):
    Finset ((actualOldHistorySymmetricProjectionBank432 hs V cutV η K rV stride a).Path i j):=
  (Finset.univ:Finset Unit).disjSum
    (actualOldHistorySymmetricFullSignKeep432 hs U V cutU cutV η K a rU rV stride keep i j)

end
end Step17Source.Occupied.Marked
