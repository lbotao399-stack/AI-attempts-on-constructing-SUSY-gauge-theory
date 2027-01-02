import ActualOldHistorySymLiteralWickReadLiftIso432
import ActualCorrectedSymActualResidualReadJan02
import ActualCorrectedSymWickShapeSquareJan02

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
local notation "R" z ζ=>actualCorrectedSymLiteralActualResidualReadJan02 hs s X X' Y Y' U U' cutF cutC η K a rX rY rC hx hy hu Gin Gin' hGin z ζ
local notation "Z" z ζ=>actualCorrectedSymLiteralActualResolventReadJan02 hs s X X' Y Y' U U' cutF cutC η K a rX rY rC hx hy hu Gin Gin' hGin z ζ

theorem actualCorrectedSymResidualReadLiftIsoJan02(z ζ:ℂ):
    (R z ζ).liftIso=actualCorrectedSymCompressionResidualBetweenIsoJan02 hs s X X' Y Y' U U' cutF cutC
      η K a rX rX rY rY rC rC Gin Gin' hGin.liftIso z z ζ ζ:=by
  have rawEq:=actualCorrectedSymLiteralRawProductReadIsoJan02 hs s X X' Y Y' U U' cutF cutC η K a
    rX rY rC hx hy hu Gin Gin' hGin z ζ
  -- Residual and raw product are different numerical banks:
  -- compare their identical dependent Path shape, not typed bank equality.
  have shapeEq:=congrArg (fun v=>v.shape) rawEq
  unfold actualCorrectedSymLiteralActualResidualReadJan02 actualCorrectedSymLiteralResidualFromFlatSquareJan02
    actualCorrectedSymLiteralResidualAgreementJan02 actualOldCompressionResidualReadAgreement432
    actualCorrectedSymCompressionResidualBetweenIsoJan02 ActualCountablePathReadAgreement432.liftIso
  congr 1
  exact shapeEq

theorem actualCorrectedSymResolventReadLiftIsoJan02(z ζ:ℂ):
    (Z z ζ).liftIso=actualCorrectedSymCompressionResolventBetweenIsoJan02 hs s X X' Y Y' U U' cutF cutC
      η K a rX rX rY rY rC rC Gin Gin' hGin.liftIso z z ζ ζ:=by
  simp [actualCorrectedSymLiteralActualResolventReadJan02,actualCorrectedSymLiteralResolventAgreementJan02,
    actualCorrectedSymCompressionResolventBetweenIsoJan02,ActualOldColorPathLiftIso432.compressionInverse,
    actualCorrectedSymResidualReadLiftIsoJan02,actualOldHistoryLiteralCorrectorAgreement432,
    ActualCountablePathReadAgreement432.liftIso]

def actualCorrectedSymActualKTReadJan02(z:ℂ):=
  actualCorrectedSymLiteralKTAgreementJan02 hs s X X' Y Y' U U' cutF cutC η K a rX rY rC hx hy hu Gin Gin' hGin z (Z z 0)

theorem actualCorrectedSymKTReadLiftIsoJan02(z:ℂ):
    (actualCorrectedSymActualKTReadJan02 hs s X X' Y Y' U U' cutF cutC η K a rX rY rC hx hy hu Gin Gin' hGin z).liftIso=
      actualCorrectedSymKTBetweenIsoJan02 hs s X X' Y Y' U U' cutF cutC η K a rX rX rY rY rC rC
        Gin Gin' hGin.liftIso z z:=by
  have hP:=actualOldHistorySymmetricProjectionReadLiftIso432 hs Y Y' cutF η K a rY 1 hy
  have hH:=actualOldHistorySymmetricProjectionReadLiftIso432 (hs++[s]) U U' cutC η K a rC s.L hu
  simp [actualCorrectedSymActualKTReadJan02,actualCorrectedSymLiteralKTAgreementJan02,
    actualCorrectedSymKTBetweenIsoJan02,ActualCountablePathReadAgreement432.KT,ActualOldColorPathLiftIso432.KT,
    actualCorrectedSymLiteralBAgreementJan02,ActualCountablePathReadAgreement432.actualHistoryLiteralStationaryC,
    ActualOldColorPathLiftIso432.stationaryC,
    hP,hH,actualCorrectedSymResolventReadLiftIsoJan02,actualFirstVariableSmoothReadAgreement432,
    ActualCountablePathReadAgreement432.liftIso]

def actualCorrectedSymActualRawWickReadJan02(z:ℂ):=
  actualCorrectedSymLiteralRawWickAgreementJan02 hs s X X' Y Y' U U' cutF cutC η K a rX rY rC hx hy hu
    Gin Gin' hGin z
    (actualCorrectedSymActualKTReadJan02 hs s X X' Y Y' U U' cutF cutC η K a rX rY rC hx hy hu Gin Gin' hGin z)

theorem actualCorrectedSymParticleReadLiftIsoJan02(z:ℂ):
    (actualCorrectedSymActualRawWickReadJan02 hs s X X' Y Y' U U' cutF cutC η K a rX rY rC hx hy hu Gin Gin' hGin z).Ep.liftIso=
      actualCorrectedSymParticleBetweenIsoJan02 hs s X X' Y Y' U U' cutF cutC η K a rX rX rY rY rC rC
        Gin Gin' hGin.liftIso z z:=by
  simp [actualCorrectedSymActualRawWickReadJan02,actualCorrectedSymLiteralRawWickAgreementJan02,
    actualBuildPhysicalWickReadAgreement432,ActualCountablePathReadAgreement432.particleEnd,
    ActualOldColorPathLiftIso432.particle,actualCorrectedSymParticleBetweenIsoJan02,
    actualCorrectedSymKTReadLiftIsoJan02,actualFirstVariableSmoothReadAgreement432,
    ActualCountablePathReadAgreement432.liftIso]

theorem actualCorrectedSymHoleReadLiftIsoJan02(z:ℂ):
    (actualCorrectedSymActualRawWickReadJan02 hs s X X' Y Y' U U' cutF cutC η K a rX rY rC hx hy hu Gin Gin' hGin z).Eh.liftIso=
      actualCorrectedSymHoleBetweenIsoJan02 hs s X X' Y Y' U U' cutF cutC η K a rX rX rY rY rC rC
        Gin Gin' hGin.liftIso z z:=by
  have hP:=actualOldHistorySymmetricProjectionReadLiftIso432 hs Y Y' cutF η K a rY 1 hy
  have hH:=actualOldHistorySymmetricProjectionReadLiftIso432 (hs++[s]) U U' cutC η K a rC s.L hu
  simp [actualCorrectedSymActualRawWickReadJan02,actualCorrectedSymLiteralRawWickAgreementJan02,
    actualBuildPhysicalWickReadAgreement432,ActualCountablePathReadAgreement432.holeEnd,
    ActualOldColorPathLiftIso432.hole,actualCorrectedSymHoleBetweenIsoJan02,
    actualCorrectedSymLiteralBAgreementJan02,ActualCountablePathReadAgreement432.actualHistoryLiteralStationaryC,
    ActualOldColorPathLiftIso432.stationaryC,hP,hH,
    actualCorrectedSymKTReadLiftIsoJan02,actualFirstVariableSmoothReadAgreement432,
    ActualCountablePathReadAgreement432.liftIso]

end Step17Source.Occupied.Marked
