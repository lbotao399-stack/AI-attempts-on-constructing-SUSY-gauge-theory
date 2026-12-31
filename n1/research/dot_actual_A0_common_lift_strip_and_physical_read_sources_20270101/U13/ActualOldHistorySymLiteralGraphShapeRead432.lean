import ActualOldHistorySymLiteralSharpWickRead432

/-! Actual grouped output graph on the same chronological
history and corrected same-X chart. True outgoing measured
stationary path bank kept (zero scalar only in the flat
comparison). Raw graph and flat label square retain the
actual KT/right AG/H and stationary C signs. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo ActualOldPathShapeSquare432 ActualCountablePathReadAgreement432
noncomputable section
variable {N M:ℕ+}{Read:Type}{agree:Read→Prop}
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (X X':Paper.GaugeField N)(U U':Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rX:(Paper.Lattice N×Fin 4)→List Read)(rC:(Paper.Lattice M×Fin 4)→List Read)
variable (hx:∀e,(∀b∈rX e,agree b)→X e=X' e)
variable (hu:∀e,(∀b∈rC e,agree b)→U e=U' e)
variable (Gin Gin':ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
variable (Gout Gout':ActualCountableColorPath (SpinSite M) (SpinSite M) Read)
variable (uG:ActualOldColorPathLiftIso432 Gin Gin')
variable (uGo:ActualOldColorPathLiftIso432 Gout Gout')
local notation "e0"=> (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:ActualOldColorPathLiftIso432 Gin (Gin.scale 0))
local notation "e1"=> (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:ActualOldColorPathLiftIso432 Gin' (Gin'.scale 0))
local notation "o0"=> (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:ActualOldColorPathLiftIso432 Gout (Gout.scale 0))
local notation "o1"=> (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:ActualOldColorPathLiftIso432 Gout' (Gout'.scale 0))

def actualOldHistorySymGraphBetweenIso432(z w:ℂ):
    ActualOldColorPathLiftIso432
      (actualOldHistorySymGraphRawExplicit432 hs s X U cutF cutC η K a rX rC Gin Gout z)
      (actualOldHistorySymGraphRawExplicit432 hs s X' U' cutF cutC η K a rX rC Gin' Gout' w):=
  let uS:ActualOldColorPathLiftIso432 (actualOldHistoryCurrentS432 s X cutF a rX)
    (actualOldHistoryCurrentS432 s X' cutF a rX):=⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
  let uH:=actualOldHistorySymmetricProjectionIso432 (hs++[s]) U U' cutC η K a rC rC s.L
  let uC:=uGo.stationaryC uH
  let uKT:=actualOldHistorySymKTBetweenIso432 hs s X X' U U' cutF cutC η K a
    rX rX rC rC Gin Gin' uG z w
  ActualOldColorPathLiftIso432.graph uS uH uC uKT z w

theorem actualOldHistorySymGraphShapeSquare432(z:ℂ):
    ActualOldPathShapeSquare432
      (actualOldHistorySymGraphBetweenIso432 hs s X X' U U' cutF cutC η K a rX rC Gin Gin' Gout Gout' uG uGo z z)
      (actualOldHistorySymGraphBetweenIso432 hs s X (fun _=>1) U (fun _=>1) cutF cutC η K a rX rC Gin (Gin.scale 0) Gout (Gout.scale 0) e0 o0 z 0)
      (actualOldHistorySymGraphBetweenIso432 hs s X' (fun _=>1) U' (fun _=>1) cutF cutC η K a rX rC Gin' (Gin'.scale 0) Gout' (Gout'.scale 0) e1 o1 z 0)
      (actualOldHistorySymGraphBetweenIso432 hs s (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) cutF cutC η K a rX rC (Gin.scale 0) (Gin'.scale 0) (Gout.scale 0) (Gout'.scale 0) (uG.scale 0 0) (uGo.scale 0 0) 0 0):=by
  let GS:=fun V W:Paper.GaugeField N=>
    (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:
      ActualOldColorPathLiftIso432 (actualOldHistoryCurrentS432 s V cutF a rX)
        (actualOldHistoryCurrentS432 s W cutF a rX))
  have hS:ActualOldPathShapeSquare432 (GS X X') (GS X (fun _=>1)) (GS X' (fun _=>1))
      (GS (fun _=>1) (fun _=>1)):=by intro i j p;rfl
  have hGo:ActualOldPathShapeSquare432 uGo o0 o1 (uGo.scale 0 0):=by intro i j p;rfl
  have hH:=actualOldHistorySymmetricProjectionShapeSquare432 (hs++[s]) U U' (fun _=>1) (fun _=>1) cutC η K a rC s.L
  have hKT:=actualOldHistorySymKTShapeSquare432 hs s X X' U U' cutF cutC η K a rX rC Gin Gin' uG z
  exact add (scale (mul (mul (right hKT) (AG hS z z 0 0)) hH) (-1) (-1) (-1) (-1))
    (scale (stationaryC hGo hH) (-1) (-1) (-1) (-1))

variable (hGin:ActualCountablePathReadAgreement432 Gin Gin' agree)
variable (hGout:ActualCountablePathReadAgreement432 Gout Gout' agree)

def actualOldHistorySymActualRawGraphRead432(z:ℂ):
    ActualCountablePathReadAgreement432
      (actualOldHistorySymGraphRawExplicit432 hs s X U cutF cutC η K a rX rC Gin Gout z)
      (actualOldHistorySymGraphRawExplicit432 hs s X' U' cutF cutC η K a rX rC Gin' Gout' z) agree:=
  actualOldHistorySymLiteralRawOutputGraphAgreement432 hs s X X' U U' cutF cutC η K a rX rC
    hx hu Gin Gin' Gout Gout' hGout z
    (actualOldHistorySymActualKTRead432 hs s X X' U U' cutF cutC η K a rX rC hx hu Gin Gin' hGin z)

theorem actualOldHistorySymGraphReadLiftIso432(z:ℂ):
    (actualOldHistorySymActualRawGraphRead432 hs s X X' U U' cutF cutC η K a rX rC hx hu Gin Gin' Gout Gout' hGin hGout z).liftIso=
      actualOldHistorySymGraphBetweenIso432 hs s X X' U U' cutF cutC η K a rX rC
        Gin Gin' Gout Gout' hGin.liftIso hGout.liftIso z z:=by
  have hH:=actualOldHistorySymmetricProjectionReadLiftIso432 (hs++[s]) U U' cutC η K a rC s.L hu
  simp [actualOldHistorySymActualRawGraphRead432,actualOldHistorySymLiteralRawOutputGraphAgreement432,
    actualOldHistorySymGraphBetweenIso432,ActualCountablePathReadAgreement432.outGraph,
    ActualOldColorPathLiftIso432.graph,ActualCountablePathReadAgreement432.actualHistoryLiteralStationaryC,
    ActualOldColorPathLiftIso432.stationaryC,hH,actualOldHistorySymKTReadLiftIso432,
    actualFirstVariableSmoothReadAgreement432,ActualCountablePathReadAgreement432.liftIso]

def actualOldHistorySymActualFlatGraphRead432:
    ActualCountablePathReadAgreement432
      (actualOldHistorySymGraphRawExplicit432 hs s (fun _=>1) (fun _=>1) cutF cutC η K a rX rC
        (Gin.scale 0) (Gout.scale 0) 0)
      (actualOldHistorySymGraphRawExplicit432 hs s (fun _=>1) (fun _=>1) cutF cutC η K a rX rC
        (Gin'.scale 0) (Gout'.scale 0) 0) (fun _=>True):=
  actualOldHistorySymActualRawGraphRead432 hs s (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1)
    cutF cutC η K a rX rC (fun _ _=>rfl) (fun _ _=>rfl) (Gin.scale 0) (Gin'.scale 0)
    (Gout.scale 0) (Gout'.scale 0)
    (actualOldHistoryFlatStationaryAgreement432 Gin Gin' hGin)
    (actualOldHistoryFlatStationaryAgreement432 Gout Gout' hGout) 0

local notation "RG" z=>actualOldHistorySymActualRawGraphRead432 hs s X X' U U' cutF cutC η K a
  rX rC hx hu Gin Gin' Gout Gout' hGin hGout z
local notation "FG"=>actualOldHistorySymActualFlatGraphRead432 hs s cutF cutC η K a rX rC Gin Gin' Gout Gout' hGin hGout
local notation "u0" z=>actualOldHistorySymGraphBetweenIso432 hs s X (fun _=>1) U (fun _=>1)
  cutF cutC η K a rX rC Gin (Gin.scale 0) Gout (Gout.scale 0) e0 o0 z 0
local notation "u1" z=>actualOldHistorySymGraphBetweenIso432 hs s X' (fun _=>1) U' (fun _=>1)
  cutF cutC η K a rX rC Gin' (Gin'.scale 0) Gout' (Gout'.scale 0) e1 o1 z 0

theorem actualOldHistorySymFlatGraphCoefficient432(z:ℂ):
    ∀i j p,(actualOldHistorySymGraphRawExplicit432 hs s (fun _=>1) (fun _=>1) cutF cutC η K a rX rC
      (Gin.scale 0) (Gout.scale 0) 0).coeff i j ((u0 z).shape i j p)=
    (actualOldHistorySymGraphRawExplicit432 hs s (fun _=>1) (fun _=>1) cutF cutC η K a rX rC
      (Gin'.scale 0) (Gout'.scale 0) 0).coeff i j ((u1 z).shape i j ((RG z).shape i j p)):=by
  intro i j p
  have hR:=actualOldHistorySymGraphReadLiftIso432 hs s X X' U U' cutF cutC η K a rX rC hx hu Gin Gin' Gout Gout' hGin hGout z
  have hF:=actualOldHistorySymGraphReadLiftIso432 hs s (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1)
    cutF cutC η K a rX rC (fun _ _=>rfl) (fun _ _=>rfl) (Gin.scale 0) (Gin'.scale 0)
    (Gout.scale 0) (Gout'.scale 0) (actualOldHistoryFlatStationaryAgreement432 Gin Gin' hGin)
    (actualOldHistoryFlatStationaryAgreement432 Gout Gout' hGout) 0
  have hSq:=actualOldHistorySymGraphShapeSquare432 hs s X X' U U' cutF cutC η K a
    rX rC Gin Gin' Gout Gout' hGin.liftIso hGout.liftIso z i j p
  have h:(FG).shape i j ((u0 z).shape i j p)=(u1 z).shape i j ((RG z).shape i j p):=by
    change (FG).liftIso.shape i j _=(u1 z).shape i j ((RG z).liftIso.shape i j p)
    rw [hR]
    unfold actualOldHistorySymActualFlatGraphRead432
    rw [hF]
    exact hSq
  rw [←h]
  exact (FG).coefficient i j _ (fun _ _=>trivial)

def actualOldHistorySymActualGraphRead432(z:ℂ):
    ActualCountablePathReadAgreement432
      (actualOldHistorySymGraphExplicit432 hs s X U cutF cutC η K a rX rC Gin Gout z)
      (actualOldHistorySymGraphExplicit432 hs s X' U' cutF cutC η K a rX rC Gin' Gout' z) agree:=
  actualOldGroupedOutputGraphReadAgreement432 _ _ _ _ (u0 z).shape (u1 z).shape s.L U U' rC a agree
    (RG z)
    (actualOldHistorySymFlatGraphCoefficient432 hs s X X' U U' cutF cutC η K a rX rC hx hu
      Gin Gin' Gout Gout' hGin hGout z) hu

end Step17Source.Occupied.Marked
