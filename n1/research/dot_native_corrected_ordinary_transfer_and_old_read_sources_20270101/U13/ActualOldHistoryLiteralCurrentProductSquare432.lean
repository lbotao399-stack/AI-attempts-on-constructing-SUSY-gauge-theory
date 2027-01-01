import ActualOldHistoryLiteralProductReadIso432

/-! Full actual raw-flat product shape square, directly
constructing the physical common-label receipt. Old/new chart
numerical values and flat wave differ; all fixed history
primitive labels and previous stationary shape are exact. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo ActualOldPathShapeSquare432
noncomputable section
variable {N M:ℕ+}{Read:Type}

theorem actualOldHistoryBandProjectionSquare432
    (hs:List ActualSmoothOccupiedStep)(U1 U2 U3 U4:Paper.GaugeField N)
    (cut:Paper.Lattice N)(η K a:ℝ)(r:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ):
    ActualOldPathShapeSquare432
      (actualOldHistoryBandProjectionIso432 hs U1 U2 cut η K a r r stride)
      (actualOldHistoryBandProjectionIso432 hs U1 U3 cut η K a r r stride)
      (actualOldHistoryBandProjectionIso432 hs U2 U4 cut η K a r r stride)
      (actualOldHistoryBandProjectionIso432 hs U3 U4 cut η K a r r stride):=by
  let T:=fun U V:Paper.GaugeField N=>
    (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:
      ActualOldColorPathLiftIso432 (actualOldHistoryBandTransportBank432 hs U cut r stride a)
        (actualOldHistoryBandTransportBank432 hs V cut r stride a))
  let E:=fun U V:Paper.GaugeField N=>
    (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:
      ActualOldColorPathLiftIso432 (actualOldHistoryBandErrorBank432 hs U cut η K r stride a)
        (actualOldHistoryBandErrorBank432 hs V cut η K r stride a))
  have hT:ActualOldPathShapeSquare432 (T U1 U2) (T U1 U3) (T U2 U4) (T U3 U4):=by intro i j p;rfl
  have hE:ActualOldPathShapeSquare432 (E U1 U2) (E U1 U3) (E U2 U4) (E U3 U4):=by intro i j p;rfl
  unfold actualOldHistoryBandProjectionIso432
  exact scale (add (refl _) (mul hT
    (series (fun n=>pow hE n) actualBandBinomialCoefficient actualBandBinomialCoefficient
      actualBandBinomialCoefficient actualBandBinomialCoefficient))) (1/2) (1/2) (1/2) (1/2)

variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (X X':Paper.GaugeField N)(U U':Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rX:(Paper.Lattice N×Fin 4)→List Read)(rC:(Paper.Lattice M×Fin 4)→List Read)
variable (Gin Gin':ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
variable (uG:ActualOldColorPathLiftIso432 Gin Gin')

/-- Across raw→flat at each side use the literal scale-zero
same label map; across charts use the same true previous
stationary iso. This primitive square propagates through every
band projection power and compression product constructor. -/
theorem actualOldHistoryLiteralCurrentProductSquare432(z ζ:ℂ):
    ActualOldPathShapeSquare432
      (actualOldHistoryCurrentProductIso432 hs s X X' U U' cutF cutC η K a rX rX rC rC
        Gin Gin' uG z z ζ ζ)
      (actualOldHistoryCurrentProductIso432 hs s X (fun _=>1) U (fun _=>1) cutF cutC η K a rX rX rC rC
        Gin (Gin.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z 0 ζ ζ)
      (actualOldHistoryCurrentProductIso432 hs s X' (fun _=>1) U' (fun _=>1) cutF cutC η K a rX rX rC rC
        Gin' (Gin'.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z 0 ζ ζ)
      (actualOldHistoryCurrentProductIso432 hs s (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1)
        cutF cutC η K a rX rX rC rC (Gin.scale 0) (Gin'.scale 0) (uG.scale 0 0) 0 0 ζ ζ):=by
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
  have hP:=actualOldHistoryBandProjectionSquare432 hs X X' (fun _=>1) (fun _=>1) cutF η K a rX 1
  have hH:=actualOldHistoryBandProjectionSquare432 (hs++[s]) U U' (fun _=>1) (fun _=>1) cutC η K a rC s.L
  unfold actualOldHistoryCurrentProductIso432
  exact compressionProduct hS hP (add (refl _) (stationaryC hG hP)) hH hA z z 0 0 ζ ζ ζ ζ

end Step17Source.Occupied.Marked
