import ActualOldHistorySymLiteralActualResidualRead432
import ActualOldHistorySymLiteralWickShapeSquare432

/-! Exact literal raw/flat endpoint read shape correspondence
for the chosen final symmetric kernel. Every actual
resolvent power uses the same primitive paired residual
label; the source comparison is not an inverse equality.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo ActualCountablePathReadAgreement432
noncomputable section
variable {N M:ℕ+}{Read:Type}{agree:Read→Prop}
namespace ActualCountablePathReadAgreement432
variable {I J K:Type}
@[simp] theorem liftIso_left_fourier {A B:ActualCountableColorPath (I⊕J) K Read}
    (h:ActualCountablePathReadAgreement432 A B agree):h.left.liftIso=h.liftIso.left:=rfl
@[simp] theorem liftIso_right_fourier {A B:ActualCountableColorPath (I⊕J) K Read}
    (h:ActualCountablePathReadAgreement432 A B agree):h.right.liftIso=h.liftIso.right:=rfl
@[simp] theorem liftIso_row_fourier
    {A A':ActualCountableColorPath I K Read}{B B':ActualCountableColorPath J K Read}
    (h:ActualCountablePathReadAgreement432 A A' agree)(g:ActualCountablePathReadAgreement432 B B' agree):
    (h.row g).liftIso=h.liftIso.row g.liftIso:=rfl
end ActualCountablePathReadAgreement432
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (X X':Paper.GaugeField N)(U U':Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rX:(Paper.Lattice N×Fin 4)→List Read)(rC:(Paper.Lattice M×Fin 4)→List Read)
variable (hx:∀e,(∀b∈rX e,agree b)→X e=X' e)
variable (hu:∀e,(∀b∈rC e,agree b)→U e=U' e)
variable (Gin Gin':ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
variable (hGin:ActualCountablePathReadAgreement432 Gin Gin' agree)
local notation "R" z ζ=>actualOldHistorySymLiteralActualResidualRead432 hs s X X' U U' cutF cutC η K a rX rC hx hu Gin Gin' hGin z ζ
local notation "Z" z ζ=>actualOldHistorySymLiteralActualResolventRead432 hs s X X' U U' cutF cutC η K a rX rC hx hu Gin Gin' hGin z ζ

theorem actualOldHistorySymResidualReadLiftIso432(z ζ:ℂ):
    (R z ζ).liftIso=actualOldHistorySymCompressionResidualBetweenIso432 hs s X X' U U' cutF cutC
      η K a rX rX rC rC Gin Gin' hGin.liftIso z z ζ ζ:=by
  have rawEq:=actualOldHistorySymLiteralRawProductReadIso432 hs s X X' U U' cutF cutC η K a
    rX rC hx hu Gin Gin' hGin z ζ
  -- Residual and raw product are different numerical banks:
  -- compare their identical dependent Path shape, not typed bank equality.
  have shapeEq:=congrArg (fun v=>v.shape) rawEq
  unfold actualOldHistorySymLiteralActualResidualRead432 actualOldHistorySymLiteralResidualFromFlatSquare432
    actualOldHistorySymLiteralResidualAgreement432 actualOldCompressionResidualReadAgreement432
    actualOldHistorySymCompressionResidualBetweenIso432 ActualCountablePathReadAgreement432.liftIso
  congr 1
  exact shapeEq

theorem actualOldHistorySymResolventReadLiftIso432(z ζ:ℂ):
    (Z z ζ).liftIso=actualOldHistorySymCompressionResolventBetweenIso432 hs s X X' U U' cutF cutC
      η K a rX rX rC rC Gin Gin' hGin.liftIso z z ζ ζ:=by
  simp [actualOldHistorySymLiteralActualResolventRead432,actualOldHistorySymLiteralResolventAgreement432,
    actualOldHistorySymCompressionResolventBetweenIso432,ActualOldColorPathLiftIso432.compressionInverse,
    actualOldHistorySymResidualReadLiftIso432,actualOldHistoryLiteralCorrectorAgreement432,
    ActualCountablePathReadAgreement432.liftIso]

def actualOldHistorySymActualKTRead432(z:ℂ):=
  actualOldHistorySymLiteralKTAgreement432 hs s X X' U U' cutF cutC η K a rX rC hx hu Gin Gin' hGin z (Z z 0)

theorem actualOldHistorySymKTReadLiftIso432(z:ℂ):
    (actualOldHistorySymActualKTRead432 hs s X X' U U' cutF cutC η K a rX rC hx hu Gin Gin' hGin z).liftIso=
      actualOldHistorySymKTBetweenIso432 hs s X X' U U' cutF cutC η K a rX rX rC rC
        Gin Gin' hGin.liftIso z z:=by
  have hP:=actualOldHistorySymmetricProjectionReadLiftIso432 hs X X' cutF η K a rX 1 hx
  have hH:=actualOldHistorySymmetricProjectionReadLiftIso432 (hs++[s]) U U' cutC η K a rC s.L hu
  simp [actualOldHistorySymActualKTRead432,actualOldHistorySymLiteralKTAgreement432,
    actualOldHistorySymKTBetweenIso432,ActualCountablePathReadAgreement432.KT,ActualOldColorPathLiftIso432.KT,
    actualOldHistorySymLiteralBAgreement432,ActualCountablePathReadAgreement432.actualHistoryLiteralStationaryC,
    ActualOldColorPathLiftIso432.stationaryC,
    hP,hH,actualOldHistorySymResolventReadLiftIso432,actualFirstVariableSmoothReadAgreement432,
    ActualCountablePathReadAgreement432.liftIso]

def actualOldHistorySymActualRawWickRead432(z:ℂ):=
  actualOldHistorySymLiteralRawWickAgreement432 hs s X X' U U' cutF cutC η K a rX rC hx hu
    Gin Gin' hGin z
    (actualOldHistorySymActualKTRead432 hs s X X' U U' cutF cutC η K a rX rC hx hu Gin Gin' hGin z)

theorem actualOldHistorySymParticleReadLiftIso432(z:ℂ):
    (actualOldHistorySymActualRawWickRead432 hs s X X' U U' cutF cutC η K a rX rC hx hu Gin Gin' hGin z).Ep.liftIso=
      actualOldHistorySymParticleBetweenIso432 hs s X X' U U' cutF cutC η K a rX rX rC rC
        Gin Gin' hGin.liftIso z z:=by
  simp [actualOldHistorySymActualRawWickRead432,actualOldHistorySymLiteralRawWickAgreement432,
    actualBuildPhysicalWickReadAgreement432,ActualCountablePathReadAgreement432.particleEnd,
    ActualOldColorPathLiftIso432.particle,actualOldHistorySymParticleBetweenIso432,
    actualOldHistorySymKTReadLiftIso432,actualFirstVariableSmoothReadAgreement432,
    ActualCountablePathReadAgreement432.liftIso]

theorem actualOldHistorySymHoleReadLiftIso432(z:ℂ):
    (actualOldHistorySymActualRawWickRead432 hs s X X' U U' cutF cutC η K a rX rC hx hu Gin Gin' hGin z).Eh.liftIso=
      actualOldHistorySymHoleBetweenIso432 hs s X X' U U' cutF cutC η K a rX rX rC rC
        Gin Gin' hGin.liftIso z z:=by
  have hP:=actualOldHistorySymmetricProjectionReadLiftIso432 hs X X' cutF η K a rX 1 hx
  have hH:=actualOldHistorySymmetricProjectionReadLiftIso432 (hs++[s]) U U' cutC η K a rC s.L hu
  simp [actualOldHistorySymActualRawWickRead432,actualOldHistorySymLiteralRawWickAgreement432,
    actualBuildPhysicalWickReadAgreement432,ActualCountablePathReadAgreement432.holeEnd,
    ActualOldColorPathLiftIso432.hole,actualOldHistorySymHoleBetweenIso432,
    actualOldHistorySymLiteralBAgreement432,ActualCountablePathReadAgreement432.actualHistoryLiteralStationaryC,
    ActualOldColorPathLiftIso432.stationaryC,hP,hH,
    actualOldHistorySymKTReadLiftIso432,actualFirstVariableSmoothReadAgreement432,
    ActualCountablePathReadAgreement432.liftIso]

end Step17Source.Occupied.Marked
