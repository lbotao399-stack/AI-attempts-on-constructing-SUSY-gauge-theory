import ActualOldHistoryReadLiftIsoProjection432

/-! Direct actual history primitive projection and whole raw
product lift-iso coherence. Numerical read agreement projects
to exactly the already constructed physical shape map, not
some arbitrary matched path equivalence. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo ActualCountablePathReadAgreement432
noncomputable section
variable {N M:ℕ+}{Read:Type}{agree:Read→Prop}

theorem actualOldHistoryLiteralBandProjectionReadIso432
    (hs:List ActualSmoothOccupiedStep)(U V:Paper.GaugeField N)(cut:Paper.Lattice N)
    (η K a:ℝ)(r:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)
    (h:∀e,(∀b∈r e,agree b)→U e=V e):
    (actualOldHistoryLiteralBandProjectionAgreement432 U V cut r stride a h hs η K).liftIso=
      actualOldHistoryBandProjectionIso432 hs U V cut η K a r r stride:=by
  simp [actualOldHistoryLiteralBandProjectionAgreement432,actualOldHistoryBandProjectionIso432,
    actualOldHistoryLiteralBandTransportAgreement432,actualOldHistoryLiteralBandErrorAgreement432,
    ActualCountablePathReadAgreement432.liftIso]

variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (X X':Paper.GaugeField N)(U U':Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rX:(Paper.Lattice N×Fin 4)→List Read)(rC:(Paper.Lattice M×Fin 4)→List Read)
variable (hx:∀e,(∀b∈rX e,agree b)→X e=X' e)
variable (hu:∀e,(∀b∈rC e,agree b)→U e=U' e)
variable (Gin Gin':ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
variable (hGin:ActualCountablePathReadAgreement432 Gin Gin' agree)

theorem actualOldHistoryLiteralRawProductReadIso432(z ζ:ℂ):
    (actualOldHistoryLiteralRawProductAgreement432 hs s X X' U U' cutF cutC η K a rX rC
      hx hu Gin Gin' hGin z ζ).liftIso=
      actualOldHistoryCurrentProductIso432 hs s X X' U U' cutF cutC η K a rX rX rC rC
        Gin Gin' hGin.liftIso z z ζ ζ:=by
  have hP:=actualOldHistoryLiteralBandProjectionReadIso432 hs X X' cutF η K a rX 1 hx
  have hH:=actualOldHistoryLiteralBandProjectionReadIso432 (hs++[s]) U U' cutC η K a rC s.L hu
  simp [actualOldHistoryLiteralRawProductAgreement432,actualOldHistoryCurrentProductIso432,
    actualOldHistoryLiteralBAgreement432,ActualCountablePathReadAgreement432.actualHistoryLiteralStationaryC,
    ActualOldColorPathLiftIso432.stationaryC,ActualOldColorPathLiftIso432.compressionProduct,
    hP,hH,actualFirstVariableSmoothReadAgreement432,actualOldHistoryLiteralCorrectorAgreement432,
    ActualCountablePathReadAgreement432.liftIso]

theorem actualOldHistoryLiteralFlatProductReadIso432(z ζ:ℂ):
    (actualOldHistoryLiteralFlatProductAgreement432 hs s X X' U U' cutF cutC η K a rX rC
      Gin Gin' hGin z ζ).liftIso=
      actualOldHistoryCurrentProductIso432 hs s (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1)
        cutF cutC η K a rX rX rC rC (Gin.scale 0) (Gin'.scale 0) (hGin.liftIso.scale 0 0)
        0 0 ζ ζ:=by
  unfold actualOldHistoryLiteralFlatProductAgreement432
  rw [actualOldHistoryLiteralRawProductReadIso432]
  rfl

end
end Step17Source.Occupied.Marked
