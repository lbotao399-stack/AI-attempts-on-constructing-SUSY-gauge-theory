import ActualCorrectedPositiveEnvelopeReplayJan02

/-! Actual T/E price independence of field, then recursively
complete original signed/real path syntax. No native replay
claim. -/
namespace Step17Source.Occupied.Marked
noncomputable section
variable {N:ℕ+}{Read:Type}
variable (hs:List ActualSmoothOccupiedStep)(U V:Paper.GaugeField N)
variable (cut:Paper.Lattice N)(η K a:ℝ)
variable (rU rV:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)

theorem actualHistoryUnsymEnvelopeReplayJan02 :
    ActualEnvelopeReplayJan02
      (actualOldHistoryUnsymSignIso432 hs U V cut η K a rU rV stride)
      (actualHistoryUnsymSignEnvelopeIsoJan02 hs U cut η K rU stride a)
      (actualHistoryUnsymSignEnvelopeIsoJan02 hs V cut η K rV stride a):=by
  let T:=actualOldHistoryBandTransportBank432 hs U cut rU stride a
  let T':=actualOldHistoryBandTransportBank432 hs V cut rV stride a
  let E:=actualOldHistoryBandErrorBank432 hs U cut η K rU stride a
  let E':=actualOldHistoryBandErrorBank432 hs V cut η K rV stride a
  let uT:ActualOldColorPathLiftIso432 T T':=⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
  let uE:ActualOldColorPathLiftIso432 E E':=⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
  let vT:ActualOldColorPathLiftIso432 T (actualHistoryBandTransportEntryEnvelopeJan02 hs U cut rU stride a):=
      ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
  let vT':ActualOldColorPathLiftIso432 T' (actualHistoryBandTransportEntryEnvelopeJan02 hs V cut rV stride a):=
      ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
  let vE:ActualOldColorPathLiftIso432 E (actualHistoryBandErrorEntryEnvelopeJan02 hs U cut η K rU stride a):=
      ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
  let vE':ActualOldColorPathLiftIso432 E' (actualHistoryBandErrorEntryEnvelopeJan02 hs V cut η K rV stride a):=
      ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
  have hT:ActualEnvelopeReplayJan02 uT vT vT':=by intro i j p;rfl
  have hE:ActualEnvelopeReplayJan02 uE vE vE':=by intro i j p;rfl
  exact ActualEnvelopeReplayJan02.mul uT vT vT' hT _ _ _
    (ActualEnvelopeReplayJan02.series (fun n=>uE.pow n) (fun n=>vE.pow n) (fun n=>vE'.pow n)
      (fun n=>ActualEnvelopeReplayJan02.pow uE vE vE' hE n) _ _ _)

theorem actualHistorySignedEnvelopeReplayJan02 (h:ActualStationaryHChannel):
    ActualEnvelopeReplayJan02
      (actualOldHistorySignedFullSignSummandIso432 hs U V cut η K a rU rV stride h)
      (actualHistorySignedSignEnvelopeIsoJan02 hs U cut η K rU stride a h)
      (actualHistorySignedSignEnvelopeIsoJan02 hs V cut η K rV stride a h):=
  ActualEnvelopeReplayJan02.abs _ _ _
    (ActualEnvelopeReplayJan02.scale _ _ _
      (ActualEnvelopeReplayJan02.spinSpatial _ _ _
        (actualHistoryUnsymEnvelopeReplayJan02 hs
          (actualStationaryHPullField h 0 U) (actualStationaryHPullField h 0 V)
          (actualOldSignedPhysicalPulledCut432 h 0 cut) η K a
          (rU∘actualStationaryHPositiveRead h 0) (rV∘actualStationaryHPositiveRead h 0) stride) h 0)
      _ _ _)

theorem actualHistoryAxisEnvelopeReplayJan02 :
    ActualEnvelopeReplayJan02
      (actualOldHistoryAxisFullSignAverageIso432 hs U V cut η K a rU rV stride)
      (actualHistoryAxisSignEnvelopeIsoJan02 hs U cut η K rU stride a)
      (actualHistoryAxisSignEnvelopeIsoJan02 hs V cut η K rV stride a):=by
  intro i j p
  rcases p with ⟨h,p⟩
  exact congrArg (fun C=>(1/(Fintype.card ActualStationaryHChannel:ℂ)) • C)
    (actualHistorySignedEnvelopeReplayJan02 hs U V cut η K a rU rV stride h i j p)

theorem actualHistorySymmetricEnvelopeReplayJan02 :
    ActualEnvelopeReplayJan02
      (actualOldHistorySymmetricFullSignIso432 hs U V cut η K a rU rV stride)
      (actualHistorySymmetricSignEnvelopeIsoJan02 hs U cut η K rU stride a)
      (actualHistorySymmetricSignEnvelopeIsoJan02 hs V cut η K rV stride a):=by
  let u:=actualOldHistoryAxisFullSignAverageIso432 hs U V cut η K a rU rV stride
  let v:=actualHistoryAxisSignEnvelopeIsoJan02 hs U cut η K rU stride a
  let v':=actualHistoryAxisSignEnvelopeIsoJan02 hs V cut η K rV stride a
  have h:=actualHistoryAxisEnvelopeReplayJan02 hs U V cut η K a rU rV stride
  exact ActualEnvelopeReplayJan02.abs _ _ _
    (ActualEnvelopeReplayJan02.spinRealityAverage _ _ _
      (ActualEnvelopeReplayJan02.scale _ _ _
        (ActualEnvelopeReplayJan02.add u v v' h u.adj v.adj v'.adj
          (ActualEnvelopeReplayJan02.adj u v v' h)) _ _ _))

theorem actualHistoryProjectionEnvelopeReplayJan02 :
    ActualEnvelopeReplayJan02
      (actualOldHistorySymmetricProjectionIso432 hs U V cut η K a rU rV stride)
      (actualHistoryProjectionEnvelopeIsoJan02 hs U cut η K rU stride a)
      (actualHistoryProjectionEnvelopeIsoJan02 hs V cut η K rV stride a):=
  ActualEnvelopeReplayJan02.scale _ _ _
    (ActualEnvelopeReplayJan02.add _ _ _ (fun _ _ _=>rfl) _ _ _
      (actualHistorySymmetricEnvelopeReplayJan02 hs U V cut η K a rU rV stride)) _ _ _

theorem actualHistoryProjectionCompactPriceReplayJan02(hη:0<η)(hK:0<K):
    ActualColorLabelMajorantJan02.PriceAgree
      (actualOldHistorySymmetricProjectionIso432 hs U V cut η K a rU rV stride)
      (actualHistoryProjectionCompactBlockPriceJan02 hs U cut η K rU stride a hη hK)
      (actualHistoryProjectionCompactBlockPriceJan02 hs V cut η K rV stride a hη hK):=
  actualEnvelopeBlockPriceReplayJan02 _ _ _
    (actualHistoryProjectionEnvelopeReplayJan02 hs U V cut η K a rU rV stride)
    (actualHistoryProjectionEntryDomJan02 hs U cut η K rU stride a hη hK)
    (actualHistoryProjectionEntryDomJan02 hs V cut η K rV stride a hη hK)

end
end Step17Source.Occupied.Marked
