import ActualCorrectedSymContourReadShapeJan02

/-! Corrected split Fsigma and X, same literal original symmetric per-label read and shape algebra. Native replay pending. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo ActualOldPathShapeSquare432 ActualCountablePathReadAgreement432
noncomputable section
variable {N M:ℕ+}{Read:Type}{agree:Read→Prop}
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (X X' Y Y':Paper.GaugeField N)(U U':Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rX rY:(Paper.Lattice N×Fin 4)→List Read)(rC:(Paper.Lattice M×Fin 4)→List Read)
variable (Gin Gin':ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
variable (uG:ActualOldColorPathLiftIso432 Gin Gin')
local notation "g0"=>ActualOldColorPathLiftIso432.refl Gin
local notation "g1"=>ActualOldColorPathLiftIso432.refl Gin'

theorem actualCorrectedSymContourProductShapeSquareJan02(z ζ:ℂ):
    ActualOldPathShapeSquare432
      (actualCorrectedSymCurrentProductIsoJan02 hs s X X' Y Y' U U' cutF cutC η K a
        rX rX rY rY rC rC Gin Gin' uG z z 0 0)
      (actualCorrectedSymCurrentProductIsoJan02 hs s X X Y Y U U cutF cutC η K a
        rX rX rY rY rC rC Gin Gin g0 z z 0 ζ)
      (actualCorrectedSymCurrentProductIsoJan02 hs s X' X' Y' Y' U' U' cutF cutC η K a
        rX rX rY rY rC rC Gin' Gin' g1 z z 0 ζ)
      (actualCorrectedSymCurrentProductIsoJan02 hs s X X' Y Y' U U' cutF cutC η K a
        rX rX rY rY rC rC Gin Gin' uG z z ζ ζ):=by
  let GS:=fun V W:Paper.GaugeField N=>
    (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:
      ActualOldColorPathLiftIso432 (actualOldHistoryCurrentS432 s V cutF a rX)
        (actualOldHistoryCurrentS432 s W cutF a rX))
  let GA:=fun (V W:Paper.GaugeField N)(ξ ω:ℂ)=>
    (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:
      ActualOldColorPathLiftIso432 (actualOldHistoryCellCorrectorBank432 (M:=M) hs s ξ V cutF rX a)
        (actualOldHistoryCellCorrectorBank432 hs s ω W cutF rX a))
  have hS:ActualOldPathShapeSquare432 (GS X X') (GS X X) (GS X' X') (GS X X'):=by intro i j p;rfl
  have hA:ActualOldPathShapeSquare432 (GA X X' 0 0) (GA X X 0 ζ) (GA X' X' 0 ζ) (GA X X' ζ ζ):=by intro i j p;rfl
  have hG:ActualOldPathShapeSquare432 uG g0 g1 uG:=by intro i j p;rfl
  have hP:=actualOldHistorySymmetricProjectionShapeSquare432 hs Y Y' Y Y' cutF η K a rY 1
  have hH:=actualOldHistorySymmetricProjectionShapeSquare432 (hs++[s]) U U' U U' cutC η K a rC s.L
  exact compressionProduct hS hP (add (refl _) (stationaryC hG hP)) hH hA z z z z 0 0 ζ ζ

theorem actualCorrectedSymContourResidualShapeSquareJan02(z ζ:ℂ):
    ActualOldPathShapeSquare432
      (actualCorrectedSymCompressionResidualBetweenIsoJan02 hs s X X' Y Y' U U' cutF cutC η K a
        rX rX rY rY rC rC Gin Gin' uG z z 0 0)
      (actualCorrectedSymCompressionResidualBetweenIsoJan02 hs s X X Y Y U U cutF cutC η K a
        rX rX rY rY rC rC Gin Gin g0 z z 0 ζ)
      (actualCorrectedSymCompressionResidualBetweenIsoJan02 hs s X' X' Y' Y' U' U' cutF cutC η K a
        rX rX rY rY rC rC Gin' Gin' g1 z z 0 ζ)
      (actualCorrectedSymCompressionResidualBetweenIsoJan02 hs s X X' Y Y' U U' cutF cutC η K a
        rX rX rY rY rC rC Gin Gin' uG z z ζ ζ):=
  actualCorrectedSymContourProductShapeSquareJan02 hs s X X' Y Y' U U' cutF cutC η K a
    rX rY rC Gin Gin' uG z ζ

theorem actualCorrectedSymContourResolventShapeSquareJan02(z ζ:ℂ):
    ActualOldPathShapeSquare432
      (actualCorrectedSymCompressionResolventBetweenIsoJan02 hs s X X' Y Y' U U' cutF cutC η K a
        rX rX rY rY rC rC Gin Gin' uG z z 0 0)
      (actualCorrectedSymCompressionResolventBetweenIsoJan02 hs s X X Y Y U U cutF cutC η K a
        rX rX rY rY rC rC Gin Gin g0 z z 0 ζ)
      (actualCorrectedSymCompressionResolventBetweenIsoJan02 hs s X' X' Y' Y' U' U' cutF cutC η K a
        rX rX rY rY rC rC Gin' Gin' g1 z z 0 ζ)
      (actualCorrectedSymCompressionResolventBetweenIsoJan02 hs s X X' Y Y' U U' cutF cutC η K a
        rX rX rY rY rC rC Gin Gin' uG z z ζ ζ):=by
  let GA:=fun (V W:Paper.GaugeField N)(ξ ω:ℂ)=>
    (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:
      ActualOldColorPathLiftIso432 (actualOldHistoryCellCorrectorBank432 (M:=M) hs s ξ V cutF rX a)
        (actualOldHistoryCellCorrectorBank432 hs s ω W cutF rX a))
  have hA:ActualOldPathShapeSquare432 (GA X X' 0 0) (GA X X 0 ζ) (GA X' X' 0 ζ) (GA X X' ζ ζ):=by intro i j p;rfl
  have hE:=actualCorrectedSymContourResidualShapeSquareJan02 hs s X X' Y Y' U U' cutF cutC η K a rX rY rC Gin Gin' uG z ζ
  exact mul hA (series (fun n=>pow hE n) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1))

variable (hx:∀e,(∀b∈rX e,agree b)→X e=X' e)
variable (hy:∀e,(∀b∈rY e,agree b)→Y e=Y' e)
variable (hu:∀e,(∀b∈rC e,agree b)→U e=U' e)
variable (hGin:ActualCountablePathReadAgreement432 Gin Gin' agree)
def actualCorrectedSymActualContourReadJan02(z:ℂ):
    ActualRootContourReadAgreement432
      (actualCorrectedSymContourExplicitJan02 hs s X Y U cutF cutC η K a rX rY rC Gin z)
      (actualCorrectedSymContourExplicitJan02 hs s X' Y' U' cutF cutC η K a rX rY rC Gin' z) agree where
  atZero:=actualCorrectedSymLiteralActualResolventReadJan02 hs s X X' Y Y' U U' cutF cutC η K a
    rX rY rC hx hy hu Gin Gin' hGin z 0
  atValue ζ:=actualCorrectedSymLiteralActualResolventReadJan02 hs s X X' Y Y' U U' cutF cutC η K a
    rX rY rC hx hy hu Gin Gin' hGin z ζ
  transportA ζ i j p:=(actualCorrectedSymContourResolventReadsJan02 hs s X Y U cutF cutC η K a
    rX rY rC Gin z 0 ζ i j p).symm
  commute ζ i j p:=by
    change (actualCorrectedSymLiteralActualResolventReadJan02 hs s X X' Y Y' U U' cutF cutC η K a
      rX rY rC hx hy hu Gin Gin' hGin z ζ).liftIso.shape i j _=
      _ ((actualCorrectedSymLiteralActualResolventReadJan02 hs s X X' Y Y' U U' cutF cutC η K a
        rX rY rC hx hy hu Gin Gin' hGin z 0).liftIso.shape i j p)
    rw [actualCorrectedSymResolventReadLiftIsoJan02,actualCorrectedSymResolventReadLiftIsoJan02]
    exact actualCorrectedSymContourResolventShapeSquareJan02 hs s X X' Y Y' U U' cutF cutC η K a
      rX rY rC Gin Gin' hGin.liftIso z ζ i j p

end Step17Source.Occupied.Marked
