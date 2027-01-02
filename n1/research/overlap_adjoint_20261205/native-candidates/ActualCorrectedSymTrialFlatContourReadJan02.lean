import ActualCorrectedSymContourReadJan02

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
local notation "e0"=> (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:ActualOldColorPathLiftIso432 Gin (Gin.scale 0))
local notation "e1"=> (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:ActualOldColorPathLiftIso432 Gin' (Gin'.scale 0))

theorem actualCorrectedSymTrialFlatResidualShapeSquareJan02(z w ζ:ℂ):
    ActualOldPathShapeSquare432
      (actualCorrectedSymCompressionResidualBetweenIsoJan02 hs s X X' Y Y' U U' cutF cutC η K a
        rX rX rY rY rC rC Gin Gin' uG z z ζ ζ)
      (actualCorrectedSymCompressionResidualBetweenIsoJan02 hs s X (fun _=>1) Y (fun _=>1) U (fun _=>1) cutF cutC η K a
        rX rX rY rY rC rC Gin (Gin.scale 0) e0 z w ζ ζ)
      (actualCorrectedSymCompressionResidualBetweenIsoJan02 hs s X' (fun _=>1) Y' (fun _=>1) U' (fun _=>1) cutF cutC η K a
        rX rX rY rY rC rC Gin' (Gin'.scale 0) e1 z w ζ ζ)
      (actualCorrectedSymCompressionResidualBetweenIsoJan02 hs s (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) cutF cutC η K a rX rX rY rY rC rC (Gin.scale 0) (Gin'.scale 0) (uG.scale 0 0) w w ζ ζ):=by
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
  have hG:ActualOldPathShapeSquare432 uG e0 e1 (uG.scale 0 0):=by intro i j p;rfl
  have hP:=actualOldHistorySymmetricProjectionShapeSquare432 hs Y Y' (fun _=>1) (fun _=>1) cutF η K a rY 1
  have hH:=actualOldHistorySymmetricProjectionShapeSquare432 (hs++[s]) U U' (fun _=>1) (fun _=>1) cutC η K a rC s.L
  exact compressionProduct hS hP (add (refl _) (stationaryC hG hP)) hH hA z z w w ζ ζ ζ ζ

theorem actualCorrectedSymTrialFlatResolventShapeSquareJan02(z w ζ:ℂ):
    ActualOldPathShapeSquare432
      (actualCorrectedSymCompressionResolventBetweenIsoJan02 hs s X X' Y Y' U U' cutF cutC η K a
        rX rX rY rY rC rC Gin Gin' uG z z ζ ζ)
      (actualCorrectedSymCompressionResolventBetweenIsoJan02 hs s X (fun _=>1) Y (fun _=>1) U (fun _=>1) cutF cutC η K a
        rX rX rY rY rC rC Gin (Gin.scale 0) e0 z w ζ ζ)
      (actualCorrectedSymCompressionResolventBetweenIsoJan02 hs s X' (fun _=>1) Y' (fun _=>1) U' (fun _=>1) cutF cutC η K a
        rX rX rY rY rC rC Gin' (Gin'.scale 0) e1 z w ζ ζ)
      (actualCorrectedSymCompressionResolventBetweenIsoJan02 hs s (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) cutF cutC η K a rX rX rY rY rC rC (Gin.scale 0) (Gin'.scale 0) (uG.scale 0 0) w w ζ ζ):=by
  let GA:=fun V W:Paper.GaugeField N=>
    (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:
      ActualOldColorPathLiftIso432 (actualOldHistoryCellCorrectorBank432 (M:=M) hs s ζ V cutF rX a)
        (actualOldHistoryCellCorrectorBank432 hs s ζ W cutF rX a))
  have hA:ActualOldPathShapeSquare432 (GA X X') (GA X (fun _=>1)) (GA X' (fun _=>1))
    (GA (fun _=>1) (fun _=>1)):=by intro i j p;rfl
  have hE:=actualCorrectedSymTrialFlatResidualShapeSquareJan02 hs s X X' Y Y' U U' cutF cutC η K a rX rY rC Gin Gin' uG z w ζ
  exact mul hA (series (fun n=>pow hE n) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1))

variable (hx:∀e,(∀b∈rX e,agree b)→X e=X' e)
variable (hy:∀e,(∀b∈rY e,agree b)→Y e=Y' e)
variable (hu:∀e,(∀b∈rC e,agree b)→U e=U' e)
variable (hGin:ActualCountablePathReadAgreement432 Gin Gin' agree)
local notation "A" z=>actualCorrectedSymContourExplicitJan02 hs s X Y U cutF cutC η K a rX rY rC Gin z
local notation "A'" z=>actualCorrectedSymContourExplicitJan02 hs s X' Y' U' cutF cutC η K a rX rY rC Gin' z
local notation "F" w=>actualCorrectedSymContourExplicitJan02 hs s (fun _=>1) (fun _=>1) (fun _=>1) cutF cutC η K a rX rY rC (Gin.scale 0) w
local notation "F'" w=>actualCorrectedSymContourExplicitJan02 hs s (fun _=>1) (fun _=>1) (fun _=>1) cutF cutC η K a rX rY rC (Gin'.scale 0) w
local notation "R" z=>actualCorrectedSymActualContourReadJan02 hs s X X' Y Y' U U' cutF cutC η K a
  rX rY rC Gin Gin' hx hy hu hGin z
local notation "pair" z w=>actualCorrectedSymCompressionResolventBetweenIsoJan02 hs s X (fun _=>1) Y (fun _=>1) U (fun _=>1)
  cutF cutC η K a rX rX rY rY rC rC Gin (Gin.scale 0) e0 z w 0 0
local notation "pair'" z w=>actualCorrectedSymCompressionResolventBetweenIsoJan02 hs s X' (fun _=>1) Y' (fun _=>1) U' (fun _=>1)
  cutF cutC η K a rX rX rY rY rC rC Gin' (Gin'.scale 0) e1 z w 0 0

def actualCorrectedSymTrialFlatContourReadJan02(w:ℂ):
    ActualRootContourReadAgreement432 (F w) (F' w) (fun _=>True):=
  actualCorrectedSymActualContourReadJan02 hs s (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) cutF cutC η K a rX rY rC (Gin.scale 0) (Gin'.scale 0)
    (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl) (actualOldHistoryFlatStationaryAgreement432 Gin Gin' hGin) w

/-- Each selected rooted log scalar, with actual raw/flat
trial contour at the same physical wave z, agrees before any
root or contour-path sum. -/
theorem actualCorrectedSymTrialRootLogDifferenceReadEqJan02(z:ℂ)(lo hi:ℝ)
    (i:SpinCompression N M)(p:((A z).bank 0).Path i i)
    (hr:∀e∈((A z).bank 0).reads i i p,agree e):
    actualRootLogPathDifference (A z) (F z) (fun j=>(pair z z).shape j j) lo hi i p=
      actualRootLogPathDifference (A' z) (F' z) (fun j=>(pair' z z).shape j j) lo hi i ((R z).atZero.shape i i p):=by
  let hf:=actualCorrectedSymTrialFlatContourReadJan02 hs s cutF cutC η K a rX rY rC Gin Gin' hGin z
  have hRf:=actualCorrectedSymResolventReadLiftIsoJan02 hs s X X' Y Y' U U' cutF cutC η K a rX rY rC hx hy hu Gin Gin' hGin z 0
  have hFf:=actualCorrectedSymResolventReadLiftIsoJan02 hs s (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) cutF cutC η K a rX rY rC (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl) (Gin.scale 0) (Gin'.scale 0)
    (actualOldHistoryFlatStationaryAgreement432 Gin Gin' hGin) z 0
  have hsquare:hf.atZero.shape i i ((pair z z).shape i i p)=
      (pair' z z).shape i i ((R z).atZero.shape i i p):=by
    change hf.atZero.liftIso.shape i i _=(pair' z z).shape i i ((R z).atZero.liftIso.shape i i p)
    dsimp [hf,actualCorrectedSymTrialFlatContourReadJan02,actualCorrectedSymActualContourReadJan02]
    rw [hRf,hFf]
    exact actualCorrectedSymTrialFlatResolventShapeSquareJan02 hs s X X' Y Y' U U' cutF cutC η K a
      rX rY rC Gin Gin' hGin.liftIso z z 0 i i p
  unfold actualRootLogPathDifference
  rw [actualRootLogPathReadEq432 (R z) lo hi i p hr]
  rw [←hsquare]
  rw [actualRootLogPathReadEq432 hf lo hi i ((pair z z).shape i i p) (fun _ _=>trivial)]

end Step17Source.Occupied.Marked
