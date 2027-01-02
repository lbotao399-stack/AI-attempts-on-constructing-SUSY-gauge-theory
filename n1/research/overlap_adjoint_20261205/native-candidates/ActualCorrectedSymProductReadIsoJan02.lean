import ActualCorrectedSymFlatProductReadJan02
import ActualOldHistorySymmetricBandReadLiftIso432

/-! Corrected split Fsigma and X, same literal original symmetric per-label read and shape algebra. Native replay pending. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo ActualCountablePathReadAgreement432
noncomputable section
variable {N M:ℕ+}{Read:Type}{agree:Read→Prop}

variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (X X' Y Y':Paper.GaugeField N)(U U':Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rX rY:(Paper.Lattice N×Fin 4)→List Read)(rC:(Paper.Lattice M×Fin 4)→List Read)
variable (hx:∀e,(∀b∈rX e,agree b)→X e=X' e)
variable (hy:∀e,(∀b∈rY e,agree b)→Y e=Y' e)
variable (hu:∀e,(∀b∈rC e,agree b)→U e=U' e)
variable (Gin Gin':ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
variable (hGin:ActualCountablePathReadAgreement432 Gin Gin' agree)

theorem actualCorrectedSymLiteralRawProductReadIsoJan02(z ζ:ℂ):
    (actualCorrectedSymLiteralRawProductAgreementJan02 hs s X X' Y Y' U U' cutF cutC η K a rX rY rC
      hx hy hu Gin Gin' hGin z ζ).liftIso=
      actualCorrectedSymCurrentProductIsoJan02 hs s X X' Y Y' U U' cutF cutC η K a rX rX rY rY rC rC
        Gin Gin' hGin.liftIso z z ζ ζ:=by
  have hP:=actualOldHistorySymmetricProjectionReadLiftIso432 hs Y Y' cutF η K a rY 1 hy
  have hH:=actualOldHistorySymmetricProjectionReadLiftIso432 (hs++[s]) U U' cutC η K a rC s.L hu
  simp [actualCorrectedSymLiteralRawProductAgreementJan02,actualCorrectedSymCurrentProductIsoJan02,
    actualCorrectedSymLiteralBAgreementJan02,ActualCountablePathReadAgreement432.actualHistoryLiteralStationaryC,
    ActualOldColorPathLiftIso432.stationaryC,ActualOldColorPathLiftIso432.compressionProduct,
    hP,hH,actualFirstVariableSmoothReadAgreement432,actualOldHistoryLiteralCorrectorAgreement432,
    ActualCountablePathReadAgreement432.liftIso]

theorem actualCorrectedSymLiteralFlatProductReadIsoJan02(z ζ:ℂ):
    (actualCorrectedSymLiteralFlatProductAgreementJan02 hs s X X' Y Y' U U' cutF cutC η K a rX rY rC
      Gin Gin' hGin z ζ).liftIso=
      actualCorrectedSymCurrentProductIsoJan02 hs s (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) cutF cutC η K a rX rX rY rY rC rC (Gin.scale 0) (Gin'.scale 0) (hGin.liftIso.scale 0 0)
        0 0 ζ ζ:=by
  unfold actualCorrectedSymLiteralFlatProductAgreementJan02
  rw [actualCorrectedSymLiteralRawProductReadIsoJan02]
  rfl

end
end Step17Source.Occupied.Marked
