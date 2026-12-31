import ActualOldHistorySymLiteralFlatProductRead432
import ActualOldHistorySymmetricBandReadLiftIso432

/-! Direct actual history primitive projection and whole raw
product lift-iso coherence. Numerical read agreement projects
to exactly the already constructed physical shape map, not
some arbitrary matched path equivalence. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo ActualCountablePathReadAgreement432
noncomputable section
variable {N M:ℕ+}{Read:Type}{agree:Read→Prop}

variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (X X':Paper.GaugeField N)(U U':Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rX:(Paper.Lattice N×Fin 4)→List Read)(rC:(Paper.Lattice M×Fin 4)→List Read)
variable (hx:∀e,(∀b∈rX e,agree b)→X e=X' e)
variable (hu:∀e,(∀b∈rC e,agree b)→U e=U' e)
variable (Gin Gin':ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
variable (hGin:ActualCountablePathReadAgreement432 Gin Gin' agree)

theorem actualOldHistorySymLiteralRawProductReadIso432(z ζ:ℂ):
    (actualOldHistorySymLiteralRawProductAgreement432 hs s X X' U U' cutF cutC η K a rX rC
      hx hu Gin Gin' hGin z ζ).liftIso=
      actualOldHistorySymCurrentProductIso432 hs s X X' U U' cutF cutC η K a rX rX rC rC
        Gin Gin' hGin.liftIso z z ζ ζ:=by
  have hP:=actualOldHistorySymmetricProjectionReadLiftIso432 hs X X' cutF η K a rX 1 hx
  have hH:=actualOldHistorySymmetricProjectionReadLiftIso432 (hs++[s]) U U' cutC η K a rC s.L hu
  simp [actualOldHistorySymLiteralRawProductAgreement432,actualOldHistorySymCurrentProductIso432,
    actualOldHistorySymLiteralBAgreement432,ActualCountablePathReadAgreement432.actualHistoryLiteralStationaryC,
    ActualOldColorPathLiftIso432.stationaryC,ActualOldColorPathLiftIso432.compressionProduct,
    hP,hH,actualFirstVariableSmoothReadAgreement432,actualOldHistoryLiteralCorrectorAgreement432,
    ActualCountablePathReadAgreement432.liftIso]

theorem actualOldHistorySymLiteralFlatProductReadIso432(z ζ:ℂ):
    (actualOldHistorySymLiteralFlatProductAgreement432 hs s X X' U U' cutF cutC η K a rX rC
      Gin Gin' hGin z ζ).liftIso=
      actualOldHistorySymCurrentProductIso432 hs s (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1)
        cutF cutC η K a rX rX rC rC (Gin.scale 0) (Gin'.scale 0) (hGin.liftIso.scale 0 0)
        0 0 ζ ζ:=by
  unfold actualOldHistorySymLiteralFlatProductAgreement432
  rw [actualOldHistorySymLiteralRawProductReadIso432]
  rfl

end
end Step17Source.Occupied.Marked
