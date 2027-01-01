import ActualOldHistorySymmetricBandReadLiftIso432
import ActualOldHistoryRectangularShapeSquare432

/-! Four actual full sign symmetry-labelled shape maps commute
on fixed original history, both raw charts and their literal
flat comparison. Every h/spin/adjoint/reality tag stays the
same, and the original degree power square is inductive.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo ActualOldPathShapeSquare432
noncomputable section
variable {N:ℕ+}{Read:Type}
namespace ActualOldPathShapeSquare432
variable {A B C D:ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
variable {r:ActualOldColorPathLiftIso432 A B}{u:ActualOldColorPathLiftIso432 A C}
variable {v:ActualOldColorPathLiftIso432 B D}{f:ActualOldColorPathLiftIso432 C D}
theorem spinSpatial(hS:ActualOldPathShapeSquare432 r u v f)
    (h:ActualStationaryHChannel)(t:Paper.Lattice N):
    ActualOldPathShapeSquare432 (r.spinSpatial h t) (u.spinSpatial h t)
      (v.spinSpatial h t) (f.spinSpatial h t):=by
  intro i j p
  exact congrArg (fun q=>⟨p.1,⟨p.2.1,q⟩⟩)
    (hS (actualStationaryHSpatialInv h t i.1,p.1)
      (actualStationaryHSpatialInv h t j.1,p.2.1) p.2.2)

theorem spinRealityImage(hS:ActualOldPathShapeSquare432 r u v f):
    ActualOldPathShapeSquare432 r.spinRealityImage u.spinRealityImage
      v.spinRealityImage f.spinRealityImage:=by
  intro i j p
  exact congrArg (fun q=>⟨p.1,⟨p.2.1,q⟩⟩) (hS (i.1,p.1) (j.1,p.2.1) p.2.2)

theorem spinRealityAverage(hS:ActualOldPathShapeSquare432 r u v f):
    ActualOldPathShapeSquare432 r.spinRealityAverage u.spinRealityAverage
      v.spinRealityAverage f.spinRealityAverage:=
  scale (add hS (spinRealityImage hS)) (1/2) (1/2) (1/2) (1/2)
end ActualOldPathShapeSquare432

variable (hs:List ActualSmoothOccupiedStep)
variable (U1 U2 U3 U4:Paper.GaugeField N)
variable (cut:Paper.Lattice N)(η K a:ℝ)
variable (r:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)

theorem actualOldHistoryUnsymSignShapeSquare432:
    ActualOldPathShapeSquare432
      (actualOldHistoryUnsymSignIso432 hs U1 U2 cut η K a r r stride)
      (actualOldHistoryUnsymSignIso432 hs U1 U3 cut η K a r r stride)
      (actualOldHistoryUnsymSignIso432 hs U2 U4 cut η K a r r stride)
      (actualOldHistoryUnsymSignIso432 hs U3 U4 cut η K a r r stride):=by
  let T:=fun U V:Paper.GaugeField N=>
    (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:
      ActualOldColorPathLiftIso432 (actualOldHistoryBandTransportBank432 hs U cut r stride a)
        (actualOldHistoryBandTransportBank432 hs V cut r stride a))
  let E:=fun U V:Paper.GaugeField N=>
    (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:
      ActualOldColorPathLiftIso432 (actualOldHistoryBandErrorBank432 hs U cut η K r stride a)
        (actualOldHistoryBandErrorBank432 hs V cut η K r stride a))
  have hT:ActualOldPathShapeSquare432 (T U1 U2) (T U1 U3) (T U2 U4) (T U3 U4):=by intro i j p;rfl
  have hE:ActualOldPathShapeSquare432 (E U1 U2) (E U1 U3) (E U2 U4) (E U3 U4):=by intro i j p;rfl
  exact mul hT (series (fun n=>pow hE n) actualBandBinomialCoefficient
    actualBandBinomialCoefficient actualBandBinomialCoefficient actualBandBinomialCoefficient)

theorem actualOldHistorySignedFullSignShapeSquare432(h:ActualStationaryHChannel):
    ActualOldPathShapeSquare432
      (actualOldHistorySignedFullSignSummandIso432 hs U1 U2 cut η K a r r stride h)
      (actualOldHistorySignedFullSignSummandIso432 hs U1 U3 cut η K a r r stride h)
      (actualOldHistorySignedFullSignSummandIso432 hs U2 U4 cut η K a r r stride h)
      (actualOldHistorySignedFullSignSummandIso432 hs U3 U4 cut η K a r r stride h):=by
  let t:Paper.Lattice N:=0
  let c:=actualOldHistorySignedAxisParity432 h
  let hi:=actualOldHistoryUnsymSignShapeSquare432 hs (actualStationaryHPullField h t U1)
    (actualStationaryHPullField h t U2) (actualStationaryHPullField h t U3)
    (actualStationaryHPullField h t U4) (actualOldSignedPhysicalPulledCut432 h t cut) η K a
    (r∘actualStationaryHPositiveRead h t) stride
  exact scale (spinSpatial hi h t) c c c c

theorem actualOldHistoryAxisFullSignShapeSquare432:
    ActualOldPathShapeSquare432
      (actualOldHistoryAxisFullSignAverageIso432 hs U1 U2 cut η K a r r stride)
      (actualOldHistoryAxisFullSignAverageIso432 hs U1 U3 cut η K a r r stride)
      (actualOldHistoryAxisFullSignAverageIso432 hs U2 U4 cut η K a r r stride)
      (actualOldHistoryAxisFullSignAverageIso432 hs U3 U4 cut η K a r r stride):=by
  intro i j p
  exact congrArg (fun q=>⟨p.1,q⟩)
    (actualOldHistorySignedFullSignShapeSquare432 hs U1 U2 U3 U4 cut η K a r stride p.1 i j p.2)

theorem actualOldHistorySymmetricProjectionShapeSquare432:
    ActualOldPathShapeSquare432
      (actualOldHistorySymmetricProjectionIso432 hs U1 U2 cut η K a r r stride)
      (actualOldHistorySymmetricProjectionIso432 hs U1 U3 cut η K a r r stride)
      (actualOldHistorySymmetricProjectionIso432 hs U2 U4 cut η K a r r stride)
      (actualOldHistorySymmetricProjectionIso432 hs U3 U4 cut η K a r r stride):=by
  let h:=actualOldHistoryAxisFullSignShapeSquare432 hs U1 U2 U3 U4 cut η K a r stride
  exact scale (add (refl _) (spinRealityAverage (scale (add h (adj h)) (1/2) (1/2) (1/2) (1/2))))
    (1/2) (1/2) (1/2) (1/2)

end
end Step17Source.Occupied.Marked
