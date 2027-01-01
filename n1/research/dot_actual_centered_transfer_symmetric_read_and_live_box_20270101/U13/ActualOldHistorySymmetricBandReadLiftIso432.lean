import ActualOldHistorySymmetricBandReadAgreement432
import ActualOldHistorySymmetricPhysicalBandLiftIso432
import ActualOldHistoryReadLiftIsoProjection432

/-! The new original chosen final-kernel read maps project
to the exact same structural lift map as the literal
symmetry-extension constructor. No independently supplied
path matching. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo ActualCountablePathReadAgreement432
noncomputable section
variable {N:ℕ+}{Read:Type}{agree:Read→Prop}
variable {A B:ActualCountableColorPath (SpinSite N) (SpinSite N) Read}

@[simp] theorem actualOldSpinSpatialReadLiftIso432
    (H:ActualCountablePathReadAgreement432 A B agree)
    (h:ActualStationaryHChannel)(t:Paper.Lattice N):
    (actualOldSpinSpatialReadAgreement432 H h t).liftIso=H.liftIso.spinSpatial h t:=rfl

@[simp] theorem actualOldSpinRealityImageReadLiftIso432
    (H:ActualCountablePathReadAgreement432 A B agree):
    (actualOldSpinRealityImageReadAgreement432 H).liftIso=H.liftIso.spinRealityImage:=rfl

@[simp] theorem actualOldSpinRealityAverageReadLiftIso432
    (H:ActualCountablePathReadAgreement432 A B agree):
    (actualOldSpinRealityAverageReadAgreement432 H).liftIso=H.liftIso.spinRealityAverage:=rfl

variable (hs:List ActualSmoothOccupiedStep)(U V:Paper.GaugeField N)
variable (cut:Paper.Lattice N)(η K a:ℝ)(r:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)
variable (hr:∀e,(∀b∈r e,agree b)→U e=V e)

theorem actualOldHistorySignedFullSignReadLiftIso432(h:ActualStationaryHChannel):
    (actualOldHistorySignedFullSignReadAgreement432 U V cut r stride a hr hs η K h).liftIso=
      actualOldHistorySignedFullSignSummandIso432 hs U V cut η K a r r stride h:=by
  simp [actualOldHistorySignedFullSignReadAgreement432,actualOldHistorySignedFullSignSummandIso432,
    actualOldHistoryUnsymSignIso432,actualOldHistoryLiteralBandTransportAgreement432,
    actualOldHistoryLiteralBandErrorAgreement432,ActualCountablePathReadAgreement432.liftIso]

theorem actualOldHistoryAxisFullSignReadLiftIso432:
    (actualOldHistoryAxisFullSignReadAgreement432 U V cut r stride a hr hs η K).liftIso=
      actualOldHistoryAxisFullSignAverageIso432 hs U V cut η K a r r stride:=by
  have h:=actualOldHistorySignedFullSignReadLiftIso432 hs U V cut η K a r stride hr
  unfold actualOldHistoryAxisFullSignReadAgreement432 actualOldHistoryAxisFullSignAverageIso432
    ActualCountablePathReadAgreement432.liftIso
  congr 1
  funext i j
  congr 1
  funext k
  exact congrArg (fun u=>u.shape i j) (h k)

theorem actualOldHistorySymmetricProjectionReadLiftIso432:
    (actualOldHistorySymmetricProjectionReadAgreement432 U V cut r stride a hr hs η K).liftIso=
      actualOldHistorySymmetricProjectionIso432 hs U V cut η K a r r stride:=by
  simp [actualOldHistorySymmetricProjectionReadAgreement432,actualOldHistorySymmetricFullSignReadAgreement432,
    actualOldHistorySymmetricProjectionIso432,actualOldHistoryAxisFullSignReadLiftIso432]

end
end Step17Source.Occupied.Marked
