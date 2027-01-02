import ActualOldHistorySymmetricBandShapeSquare432
import ActualCorrectedSymmetricCompressionJan02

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

/-- Across raw→flat at each side use the literal scale-zero
same label map; across charts use the same true previous
stationary iso. This primitive square propagates through every
band projection power and compression product constructor. -/
theorem actualCorrectedSymLiteralCurrentProductSquareJan02(z ζ:ℂ):
    ActualOldPathShapeSquare432
      (actualCorrectedSymCurrentProductIsoJan02 hs s X X' Y Y' U U' cutF cutC η K a rX rX rY rY rC rC
        Gin Gin' uG z z ζ ζ)
      (actualCorrectedSymCurrentProductIsoJan02 hs s X (fun _=>1) Y (fun _=>1) U (fun _=>1) cutF cutC η K a rX rX rY rY rC rC
        Gin (Gin.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z 0 ζ ζ)
      (actualCorrectedSymCurrentProductIsoJan02 hs s X' (fun _=>1) Y' (fun _=>1) U' (fun _=>1) cutF cutC η K a rX rX rY rY rC rC
        Gin' (Gin'.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z 0 ζ ζ)
      (actualCorrectedSymCurrentProductIsoJan02 hs s (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) cutF cutC η K a rX rX rY rY rC rC (Gin.scale 0) (Gin'.scale 0) (uG.scale 0 0) 0 0 ζ ζ):=by
  let GS:=fun V W:Paper.GaugeField N=>
    (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:
      ActualOldColorPathLiftIso432 (actualOldHistoryCurrentS432 s V cutF a rX)
        (actualOldHistoryCurrentS432 s W cutF a rX))
  let GA:=fun V W:Paper.GaugeField N=>
    (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:
      ActualOldColorPathLiftIso432 (actualOldHistoryCellCorrectorBank432 (M:=M) hs s ζ V cutF rX a)
        (actualOldHistoryCellCorrectorBank432 hs s ζ W cutF rX a))
  have hS:ActualOldPathShapeSquare432 (GS X X') (GS X (fun _=>1)) (GS X' (fun _=>1))
      (GS (fun _=>1) (fun _=>1)):=by intro i j p;rfl
  have hA:ActualOldPathShapeSquare432 (GA X X') (GA X (fun _=>1)) (GA X' (fun _=>1))
      (GA (fun _=>1) (fun _=>1)):=by intro i j p;rfl
  have hG:ActualOldPathShapeSquare432 uG
      (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:ActualOldColorPathLiftIso432 Gin (Gin.scale 0))
      (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:ActualOldColorPathLiftIso432 Gin' (Gin'.scale 0))
      (uG.scale 0 0):=by intro i j p;rfl
  have hP:=actualOldHistorySymmetricProjectionShapeSquare432 hs Y Y' (fun _=>1) (fun _=>1) cutF η K a rY 1
  have hH:=actualOldHistorySymmetricProjectionShapeSquare432 (hs++[s]) U U' (fun _=>1) (fun _=>1) cutC η K a rC s.L
  unfold actualCorrectedSymCurrentProductIsoJan02
  exact compressionProduct hS hP (add (refl _) (stationaryC hG hP)) hH hA z z 0 0 ζ ζ ζ ζ

end Step17Source.Occupied.Marked
