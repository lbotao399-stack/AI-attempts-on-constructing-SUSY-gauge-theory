import ActualOldHistorySymLiteralWickShapeSquare432
import ActualCorrectedSymCurrentProductSquareJan02
import ActualCorrectedSymmetricWickJan02

/-! Corrected split Fsigma and X, same literal original symmetric per-label read and shape algebra. Native replay pending. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo ActualOldPathShapeSquare432
noncomputable section


variable {N M:ℕ+}{Read:Type}
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (X X' Y Y':Paper.GaugeField N)(U U':Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rX rY:(Paper.Lattice N×Fin 4)→List Read)(rC:(Paper.Lattice M×Fin 4)→List Read)
variable (Gin Gin':ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
variable (uG:ActualOldColorPathLiftIso432 Gin Gin')
local notation "e0"=> (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:ActualOldColorPathLiftIso432 Gin (Gin.scale 0))
local notation "e1"=> (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:ActualOldColorPathLiftIso432 Gin' (Gin'.scale 0))

theorem actualCorrectedSymResidualShapeSquareJan02(z ζ:ℂ):
    ActualOldPathShapeSquare432
      (actualCorrectedSymCompressionResidualBetweenIsoJan02 hs s X X' Y Y' U U' cutF cutC η K a rX rX rY rY rC rC Gin Gin' uG z z ζ ζ)
      (actualCorrectedSymCompressionResidualBetweenIsoJan02 hs s X (fun _=>1) Y (fun _=>1) U (fun _=>1) cutF cutC η K a rX rX rY rY rC rC Gin (Gin.scale 0) e0 z 0 ζ ζ)
      (actualCorrectedSymCompressionResidualBetweenIsoJan02 hs s X' (fun _=>1) Y' (fun _=>1) U' (fun _=>1) cutF cutC η K a rX rX rY rY rC rC Gin' (Gin'.scale 0) e1 z 0 ζ ζ)
      (actualCorrectedSymCompressionResidualBetweenIsoJan02 hs s (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) cutF cutC η K a rX rX rY rY rC rC (Gin.scale 0) (Gin'.scale 0) (uG.scale 0 0) 0 0 ζ ζ):=
  actualCorrectedSymLiteralCurrentProductSquareJan02 hs s X X' Y Y' U U' cutF cutC η K a rX rY rC Gin Gin' uG z ζ

theorem actualCorrectedSymResolventShapeSquareJan02(z ζ:ℂ):
    ActualOldPathShapeSquare432
      (actualCorrectedSymCompressionResolventBetweenIsoJan02 hs s X X' Y Y' U U' cutF cutC η K a rX rX rY rY rC rC Gin Gin' uG z z ζ ζ)
      (actualCorrectedSymCompressionResolventBetweenIsoJan02 hs s X (fun _=>1) Y (fun _=>1) U (fun _=>1) cutF cutC η K a rX rX rY rY rC rC Gin (Gin.scale 0) e0 z 0 ζ ζ)
      (actualCorrectedSymCompressionResolventBetweenIsoJan02 hs s X' (fun _=>1) Y' (fun _=>1) U' (fun _=>1) cutF cutC η K a rX rX rY rY rC rC Gin' (Gin'.scale 0) e1 z 0 ζ ζ)
      (actualCorrectedSymCompressionResolventBetweenIsoJan02 hs s (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) cutF cutC η K a rX rX rY rY rC rC (Gin.scale 0) (Gin'.scale 0) (uG.scale 0 0) 0 0 ζ ζ):=by
  let GA:=fun V W:Paper.GaugeField N=>
    (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:
      ActualOldColorPathLiftIso432 (actualOldHistoryCellCorrectorBank432 (M:=M) hs s ζ V cutF rX a)
        (actualOldHistoryCellCorrectorBank432 hs s ζ W cutF rX a))
  have hA:ActualOldPathShapeSquare432 (GA X X') (GA X (fun _=>1)) (GA X' (fun _=>1))
      (GA (fun _=>1) (fun _=>1)):=by intro i j p;rfl
  have hE:=actualCorrectedSymResidualShapeSquareJan02 hs s X X' Y Y' U U' cutF cutC η K a rX rY rC Gin Gin' uG z ζ
  exact mul hA (series (fun n=>pow hE n) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1))

theorem actualCorrectedSymKTShapeSquareJan02(z:ℂ):
    ActualOldPathShapeSquare432
      (actualCorrectedSymKTBetweenIsoJan02 hs s X X' Y Y' U U' cutF cutC η K a rX rX rY rY rC rC Gin Gin' uG z z)
      (actualCorrectedSymKTBetweenIsoJan02 hs s X (fun _=>1) Y (fun _=>1) U (fun _=>1) cutF cutC η K a rX rX rY rY rC rC Gin (Gin.scale 0) e0 z 0)
      (actualCorrectedSymKTBetweenIsoJan02 hs s X' (fun _=>1) Y' (fun _=>1) U' (fun _=>1) cutF cutC η K a rX rX rY rY rC rC Gin' (Gin'.scale 0) e1 z 0)
      (actualCorrectedSymKTBetweenIsoJan02 hs s (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) cutF cutC η K a rX rX rY rY rC rC (Gin.scale 0) (Gin'.scale 0) (uG.scale 0 0) 0 0):=by
  let GS:=fun V W:Paper.GaugeField N=>
    (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:
      ActualOldColorPathLiftIso432 (actualOldHistoryCurrentS432 s V cutF a rX)
        (actualOldHistoryCurrentS432 s W cutF a rX))
  have hS:ActualOldPathShapeSquare432 (GS X X') (GS X (fun _=>1)) (GS X' (fun _=>1))
      (GS (fun _=>1) (fun _=>1)):=by intro i j p;rfl
  have hG:ActualOldPathShapeSquare432 uG e0 e1 (uG.scale 0 0):=by intro i j p;rfl
  have hP:=actualOldHistorySymmetricProjectionShapeSquare432 hs Y Y' (fun _=>1) (fun _=>1) cutF η K a rY 1
  have hH:=actualOldHistorySymmetricProjectionShapeSquare432 (hs++[s]) U U' (fun _=>1) (fun _=>1) cutC η K a rC s.L
  have hA:=actualCorrectedSymResolventShapeSquareJan02 hs s X X' Y Y' U U' cutF cutC η K a rX rY rC Gin Gin' uG z 0
  exact KT hS hP (add (refl _) (stationaryC hG hP)) hH hA z z 0 0

theorem actualCorrectedSymParticleShapeSquareJan02(z:ℂ):
    ActualOldPathShapeSquare432
      (actualCorrectedSymParticleBetweenIsoJan02 hs s X X' Y Y' U U' cutF cutC η K a rX rX rY rY rC rC Gin Gin' uG z z)
      (actualCorrectedSymParticleBetweenIsoJan02 hs s X (fun _=>1) Y (fun _=>1) U (fun _=>1) cutF cutC η K a rX rX rY rY rC rC Gin (Gin.scale 0) e0 z 0)
      (actualCorrectedSymParticleBetweenIsoJan02 hs s X' (fun _=>1) Y' (fun _=>1) U' (fun _=>1) cutF cutC η K a rX rX rY rY rC rC Gin' (Gin'.scale 0) e1 z 0)
      (actualCorrectedSymParticleBetweenIsoJan02 hs s (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) cutF cutC η K a rX rX rY rY rC rC (Gin.scale 0) (Gin'.scale 0) (uG.scale 0 0) 0 0):=by
  let GS:=fun V W:Paper.GaugeField N=>
    (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:
      ActualOldColorPathLiftIso432 (actualOldHistoryCurrentS432 s V cutF a rX)
        (actualOldHistoryCurrentS432 s W cutF a rX))
  have hS:ActualOldPathShapeSquare432 (GS X X') (GS X (fun _=>1)) (GS X' (fun _=>1))
      (GS (fun _=>1) (fun _=>1)):=by intro i j p;rfl
  have hKT:=actualCorrectedSymKTShapeSquareJan02 hs s X X' Y Y' U U' cutF cutC η K a rX rY rC Gin Gin' uG z
  exact mul (right hKT) (AF hS z z 0 0)

theorem actualCorrectedSymHoleShapeSquareJan02(z:ℂ):
    ActualOldPathShapeSquare432
      (actualCorrectedSymHoleBetweenIsoJan02 hs s X X' Y Y' U U' cutF cutC η K a rX rX rY rY rC rC Gin Gin' uG z z)
      (actualCorrectedSymHoleBetweenIsoJan02 hs s X (fun _=>1) Y (fun _=>1) U (fun _=>1) cutF cutC η K a rX rX rY rY rC rC Gin (Gin.scale 0) e0 z 0)
      (actualCorrectedSymHoleBetweenIsoJan02 hs s X' (fun _=>1) Y' (fun _=>1) U' (fun _=>1) cutF cutC η K a rX rX rY rY rC rC Gin' (Gin'.scale 0) e1 z 0)
      (actualCorrectedSymHoleBetweenIsoJan02 hs s (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) cutF cutC η K a rX rX rY rY rC rC (Gin.scale 0) (Gin'.scale 0) (uG.scale 0 0) 0 0):=by
  let GS:=fun V W:Paper.GaugeField N=>
    (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:
      ActualOldColorPathLiftIso432 (actualOldHistoryCurrentS432 s V cutF a rX)
        (actualOldHistoryCurrentS432 s W cutF a rX))
  have hS:ActualOldPathShapeSquare432 (GS X X') (GS X (fun _=>1)) (GS X' (fun _=>1))
      (GS (fun _=>1) (fun _=>1)):=by intro i j p;rfl
  have hKT:=actualCorrectedSymKTShapeSquareJan02 hs s X X' Y Y' U U' cutF cutC η K a rX rY rC Gin Gin' uG z
  have hG:ActualOldPathShapeSquare432 uG e0 e1 (uG.scale 0 0):=by intro i j p;rfl
  have hP:=actualOldHistorySymmetricProjectionShapeSquare432 hs Y Y' (fun _=>1) (fun _=>1) cutF η K a rY 1
  have hH:=actualOldHistorySymmetricProjectionShapeSquare432 (hs++[s]) U U' (fun _=>1) (fun _=>1) cutC η K a rC s.L
  exact mul (mul (mul (add (refl _) (stationaryC hG hP)) (left hKT)) (AG hS z z 0 0)) hH

end
end Step17Source.Occupied.Marked
