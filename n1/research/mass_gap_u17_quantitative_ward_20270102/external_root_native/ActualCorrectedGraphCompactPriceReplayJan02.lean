import ActualCorrectedPositiveEnvelopeReplayJan02

/-! Actual explicit prior graph positive replay. Both sides use
the same stored projected degree tensors and true finite
geometry/cut, not an independent G coefficient state. Source-only. -/
namespace Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.ActualExplicitCanonicalStationaryBankJan02
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
variable {N:ℕ+}{Read:Type}

/-- The actual two field evaluations have the same incoming
structural lift iso; projected finite graph price is independent
of the physical gauge transport and based curvature values. -/
theorem actualExplicitIncomingCompactPriceReplayJan02
    (G:ExplicitGraphState N)(s:ActualSmoothOccupiedStep)
    (U V:Paper.GaugeField N)(cut:Paper.Lattice N)
    (rU rV:ActualStationaryLink N→List Read)(a:ℝ):
    ActualColorLabelMajorantJan02.PriceAgree (explicitIncomingLiftIso G s U V cut rU rV a)
      (actualExplicitIncomingCompactBlockPriceJan02 G s U cut rU a)
      (actualExplicitIncomingCompactBlockPriceJan02 G s V cut rV a):=by
  cases G with
  | none=>intro i j p;exact Empty.elim p
  | some g=>
    intro i j p
    rcases p with p|p <;>
      rcases p with ⟨t,h,p⟩ <;>
      simp [actualExplicitIncomingCompactBlockPriceJan02,actualColorEnvelopeEntryMajorantJan02,
        explicitIncomingLiftIso,actualExplicitIncomingEnvelopeIsoJan02,actualExplicitGraphEnvelopeIsoJan02,
        actualExplicitPhysicalGraphEnvelopeIsoJan02,actualExplicitGraphChannelEnvelopeIsoJan02,
        actualExplicitDegreeEnvelopeIsoJan02,explicitIncomingGraphEntryEnvelopeJan02,
        explicitGraphEntryEnvelopeJan02,actualExplicitPhysicalGraphEntryEnvelopeJan02,
        actualExplicitDegreeEntryEnvelopeJan02,
        actualOldHistoryStationaryReindex432,ActualCountableColorPath.labelledEntryAbsJan02,
        actualStationaryGraphChannelPush,actualStationarySpinRealityAverage,
        actualStationarySpinSpatialPush,actualStationarySpinRealityImage,
        ActualOldColorPathLiftIso432.add,ActualOldColorPathLiftIso432.adj,
        ActualOldColorPathLiftIso432.scale,actualColorEnvelopeAbsIsoJan02,
        actualColorSpinSpatialLiftIsoJan02,actualColorSpinRealityLiftIsoJan02,
        actualColorSpinRealityAverageLiftIsoJan02,ActualCountableColorPath.add,
        ActualCountableColorPath.adj,ActualCountableColorPath.scale]

end
end Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
