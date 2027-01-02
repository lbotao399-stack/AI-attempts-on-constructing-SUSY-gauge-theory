import ActualCrossPrimaryCompressionReadMetadataJan02
import ActualExplicitRegionalShapeSquareJan02

/-! Actual corrected compression and endpoint shape squares
for FOUR completely different metadata maps and physical
fields, with common original stage and explicitly compared
prior graph shapes. Needed for original cross-primary
numeric replay through a proof-only common map. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo ActualOldPathShapeSquare432
noncomputable section
variable {N M:ℕ+}{Read:Type}
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (X1 X2 X3 X4 Y1 Y2 Y3 Y4:Paper.GaugeField N)
variable (U1 U2 U3 U4:Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rX1 rX2 rX3 rX4 rY1 rY2 rY3 rY4:(Paper.Lattice N×Fin 4)→List Read)
variable (rC1 rC2 rC3 rC4:(Paper.Lattice M×Fin 4)→List Read)
variable (G1 G2 G3 G4:ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
variable (g12:ActualOldColorPathLiftIso432 G1 G2)(g13:ActualOldColorPathLiftIso432 G1 G3)
variable (g24:ActualOldColorPathLiftIso432 G2 G4)(g34:ActualOldColorPathLiftIso432 G3 G4)
variable (hG:ActualOldPathShapeSquare432 g12 g13 g24 g34)
local notation "Prod12" z ζ=>actualCorrectedSymCurrentProductIsoJan02
  hs s X1 X2 Y1 Y2 U1 U2 cutF cutC η K a rX1 rX2 rY1 rY2 rC1 rC2 G1 G2 g12 z z ζ ζ
local notation "Prod13" z ζ=>actualCorrectedSymCurrentProductIsoJan02
  hs s X1 X3 Y1 Y3 U1 U3 cutF cutC η K a rX1 rX3 rY1 rY3 rC1 rC3 G1 G3 g13 z z ζ ζ
local notation "Prod24" z ζ=>actualCorrectedSymCurrentProductIsoJan02
  hs s X2 X4 Y2 Y4 U2 U4 cutF cutC η K a rX2 rX4 rY2 rY4 rC2 rC4 G2 G4 g24 z z ζ ζ
local notation "Prod34" z ζ=>actualCorrectedSymCurrentProductIsoJan02
  hs s X3 X4 Y3 Y4 U3 U4 cutF cutC η K a rX3 rX4 rY3 rY4 rC3 rC4 G3 G4 g34 z z ζ ζ
local notation "Res12" z ζ=>actualCorrectedSymCompressionResidualBetweenIsoJan02
  hs s X1 X2 Y1 Y2 U1 U2 cutF cutC η K a rX1 rX2 rY1 rY2 rC1 rC2 G1 G2 g12 z z ζ ζ
local notation "Res13" z ζ=>actualCorrectedSymCompressionResidualBetweenIsoJan02
  hs s X1 X3 Y1 Y3 U1 U3 cutF cutC η K a rX1 rX3 rY1 rY3 rC1 rC3 G1 G3 g13 z z ζ ζ
local notation "Res24" z ζ=>actualCorrectedSymCompressionResidualBetweenIsoJan02
  hs s X2 X4 Y2 Y4 U2 U4 cutF cutC η K a rX2 rX4 rY2 rY4 rC2 rC4 G2 G4 g24 z z ζ ζ
local notation "Res34" z ζ=>actualCorrectedSymCompressionResidualBetweenIsoJan02
  hs s X3 X4 Y3 Y4 U3 U4 cutF cutC η K a rX3 rX4 rY3 rY4 rC3 rC4 G3 G4 g34 z z ζ ζ
local notation "Inv12" z ζ=>actualCorrectedSymCompressionResolventBetweenIsoJan02
  hs s X1 X2 Y1 Y2 U1 U2 cutF cutC η K a rX1 rX2 rY1 rY2 rC1 rC2 G1 G2 g12 z z ζ ζ
local notation "Inv13" z ζ=>actualCorrectedSymCompressionResolventBetweenIsoJan02
  hs s X1 X3 Y1 Y3 U1 U3 cutF cutC η K a rX1 rX3 rY1 rY3 rC1 rC3 G1 G3 g13 z z ζ ζ
local notation "Inv24" z ζ=>actualCorrectedSymCompressionResolventBetweenIsoJan02
  hs s X2 X4 Y2 Y4 U2 U4 cutF cutC η K a rX2 rX4 rY2 rY4 rC2 rC4 G2 G4 g24 z z ζ ζ
local notation "Inv34" z ζ=>actualCorrectedSymCompressionResolventBetweenIsoJan02
  hs s X3 X4 Y3 Y4 U3 U4 cutF cutC η K a rX3 rX4 rY3 rY4 rC3 rC4 G3 G4 g34 z z ζ ζ
local notation "Kt12" z=>actualCorrectedSymKTBetweenIsoJan02
  hs s X1 X2 Y1 Y2 U1 U2 cutF cutC η K a rX1 rX2 rY1 rY2 rC1 rC2 G1 G2 g12 z z
local notation "Kt13" z=>actualCorrectedSymKTBetweenIsoJan02
  hs s X1 X3 Y1 Y3 U1 U3 cutF cutC η K a rX1 rX3 rY1 rY3 rC1 rC3 G1 G3 g13 z z
local notation "Kt24" z=>actualCorrectedSymKTBetweenIsoJan02
  hs s X2 X4 Y2 Y4 U2 U4 cutF cutC η K a rX2 rX4 rY2 rY4 rC2 rC4 G2 G4 g24 z z
local notation "Kt34" z=>actualCorrectedSymKTBetweenIsoJan02
  hs s X3 X4 Y3 Y4 U3 U4 cutF cutC η K a rX3 rX4 rY3 rY4 rC3 rC4 G3 G4 g34 z z
local notation "Ep12" z=>actualCorrectedSymParticleBetweenIsoJan02
  hs s X1 X2 Y1 Y2 U1 U2 cutF cutC η K a rX1 rX2 rY1 rY2 rC1 rC2 G1 G2 g12 z z
local notation "Ep13" z=>actualCorrectedSymParticleBetweenIsoJan02
  hs s X1 X3 Y1 Y3 U1 U3 cutF cutC η K a rX1 rX3 rY1 rY3 rC1 rC3 G1 G3 g13 z z
local notation "Ep24" z=>actualCorrectedSymParticleBetweenIsoJan02
  hs s X2 X4 Y2 Y4 U2 U4 cutF cutC η K a rX2 rX4 rY2 rY4 rC2 rC4 G2 G4 g24 z z
local notation "Ep34" z=>actualCorrectedSymParticleBetweenIsoJan02
  hs s X3 X4 Y3 Y4 U3 U4 cutF cutC η K a rX3 rX4 rY3 rY4 rC3 rC4 G3 G4 g34 z z
local notation "Eh12" z=>actualCorrectedSymHoleBetweenIsoJan02
  hs s X1 X2 Y1 Y2 U1 U2 cutF cutC η K a rX1 rX2 rY1 rY2 rC1 rC2 G1 G2 g12 z z
local notation "Eh13" z=>actualCorrectedSymHoleBetweenIsoJan02
  hs s X1 X3 Y1 Y3 U1 U3 cutF cutC η K a rX1 rX3 rY1 rY3 rC1 rC3 G1 G3 g13 z z
local notation "Eh24" z=>actualCorrectedSymHoleBetweenIsoJan02
  hs s X2 X4 Y2 Y4 U2 U4 cutF cutC η K a rX2 rX4 rY2 rY4 rC2 rC4 G2 G4 g24 z z
local notation "Eh34" z=>actualCorrectedSymHoleBetweenIsoJan02
  hs s X3 X4 Y3 Y4 U3 U4 cutF cutC η K a rX3 rX4 rY3 rY4 rC3 rC4 G3 G4 g34 z z

theorem actualCrossPrimaryProductSquareJan02(z ζ:ℂ):
    ActualOldPathShapeSquare432 (Prod12 z ζ) (Prod13 z ζ) (Prod24 z ζ) (Prod34 z ζ):=by
  unfold actualCorrectedSymCurrentProductIsoJan02
  apply compressionProduct
  · intro i j p;rfl
  · exact actualExplicitProjectionRegionalSquareJan02 hs Y1 Y2 Y3 Y4 cutF η K a rY1 rY2 rY3 rY4 1
  · exact add (refl _) (stationaryC hG (actualExplicitProjectionRegionalSquareJan02 hs Y1 Y2 Y3 Y4 cutF η K a rY1 rY2 rY3 rY4 1))
  · exact actualExplicitProjectionRegionalSquareJan02 (hs++[s]) U1 U2 U3 U4 cutC η K a rC1 rC2 rC3 rC4 s.L
  · intro i j p;rfl

theorem actualCrossPrimaryResidualSquareJan02(z ζ:ℂ):
    ActualOldPathShapeSquare432 (Res12 z ζ) (Res13 z ζ) (Res24 z ζ) (Res34 z ζ):=by
  exact actualCrossPrimaryProductSquareJan02 hs s X1 X2 X3 X4 Y1 Y2 Y3 Y4 U1 U2 U3 U4 cutF cutC η K a rX1 rX2 rX3 rX4 rY1 rY2 rY3 rY4 rC1 rC2 rC3 rC4 G1 G2 G3 G4 g12 g13 g24 g34 hG z ζ

theorem actualCrossPrimaryResolventSquareJan02(z ζ:ℂ):
    ActualOldPathShapeSquare432 (Inv12 z ζ) (Inv13 z ζ) (Inv24 z ζ) (Inv34 z ζ):=by
  unfold actualCorrectedSymCompressionResolventBetweenIsoJan02 ActualOldColorPathLiftIso432.compressionInverse
  apply mul
  · intro i j p;rfl
  · exact series (fun n=>pow (actualCrossPrimaryResidualSquareJan02 hs s X1 X2 X3 X4 Y1 Y2 Y3 Y4 U1 U2 U3 U4 cutF cutC η K a rX1 rX2 rX3 rX4 rY1 rY2 rY3 rY4 rC1 rC2 rC3 rC4 G1 G2 G3 G4 g12 g13 g24 g34 hG z ζ) n)
      (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1)

theorem actualCrossPrimaryKTSquareJan02(z:ℂ):
    ActualOldPathShapeSquare432 (Kt12 z) (Kt13 z) (Kt24 z) (Kt34 z):=by
  unfold actualCorrectedSymKTBetweenIsoJan02
  apply KT
  · intro i j p;rfl
  · exact actualExplicitProjectionRegionalSquareJan02 hs Y1 Y2 Y3 Y4 cutF η K a rY1 rY2 rY3 rY4 1
  · exact add (refl _) (stationaryC hG (actualExplicitProjectionRegionalSquareJan02 hs Y1 Y2 Y3 Y4 cutF η K a rY1 rY2 rY3 rY4 1))
  · exact actualExplicitProjectionRegionalSquareJan02 (hs++[s]) U1 U2 U3 U4 cutC η K a rC1 rC2 rC3 rC4 s.L
  · exact actualCrossPrimaryResolventSquareJan02 hs s X1 X2 X3 X4 Y1 Y2 Y3 Y4 U1 U2 U3 U4 cutF cutC η K a rX1 rX2 rX3 rX4 rY1 rY2 rY3 rY4 rC1 rC2 rC3 rC4 G1 G2 G3 G4 g12 g13 g24 g34 hG z 0

theorem actualCrossPrimaryParticleSquareJan02(z:ℂ):
    ActualOldPathShapeSquare432 (Ep12 z) (Ep13 z) (Ep24 z) (Ep34 z):=by
  unfold actualCorrectedSymParticleBetweenIsoJan02 ActualOldColorPathLiftIso432.particle
  apply mul
  · exact right (actualCrossPrimaryKTSquareJan02 hs s X1 X2 X3 X4 Y1 Y2 Y3 Y4 U1 U2 U3 U4 cutF cutC η K a rX1 rX2 rX3 rX4 rY1 rY2 rY3 rY4 rC1 rC2 rC3 rC4 G1 G2 G3 G4 g12 g13 g24 g34 hG z)
  · apply AF;intro i j p;rfl

theorem actualCrossPrimaryHoleSquareJan02(z:ℂ):
    ActualOldPathShapeSquare432 (Eh12 z) (Eh13 z) (Eh24 z) (Eh34 z):=by
  unfold actualCorrectedSymHoleBetweenIsoJan02 ActualOldColorPathLiftIso432.hole
  apply mul
  · apply mul
    · apply mul
      · exact add (refl _) (stationaryC hG (actualExplicitProjectionRegionalSquareJan02 hs Y1 Y2 Y3 Y4 cutF η K a rY1 rY2 rY3 rY4 1))
      · exact left (actualCrossPrimaryKTSquareJan02 hs s X1 X2 X3 X4 Y1 Y2 Y3 Y4 U1 U2 U3 U4 cutF cutC η K a rX1 rX2 rX3 rX4 rY1 rY2 rY3 rY4 rC1 rC2 rC3 rC4 G1 G2 G3 G4 g12 g13 g24 g34 hG z)
    · apply AG;intro i j p;rfl
  · exact actualExplicitProjectionRegionalSquareJan02 (hs++[s]) U1 U2 U3 U4 cutC η K a rC1 rC2 rC3 rC4 s.L

/-- Exact internal M0 shape map (same as actual original
internal operator before complementary subtraction). -/
def actualCrossPrimaryInternalIsoJan02(X X' Y Y':Paper.GaugeField N)
    (U U':Paper.GaugeField M)
    (rX rX' rY rY':(Paper.Lattice N×Fin 4)→List Read)
    (rC rC':(Paper.Lattice M×Fin 4)→List Read)
    (Gin Gin':ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
    (uG:ActualOldColorPathLiftIso432 Gin Gin')(z:ℂ):=
  let S:ActualOldColorPathLiftIso432 (actualOldHistoryCurrentS432 s X cutF a rX)
    (actualOldHistoryCurrentS432 s X' cutF a rX'):=⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
  let P:=actualOldHistorySymmetricProjectionIso432 hs Y Y' cutF η K a rY rY' 1
  let B:=(ActualOldColorPathLiftIso432.refl _).add (uG.stationaryC P)
  let KT:=actualCorrectedSymKTBetweenIsoJan02 hs s X X' Y Y' U U'
    cutF cutC η K a rX rX' rY rY' rC rC' Gin Gin' uG z z
  ActualOldColorPathLiftIso432.internal S B KT z z
local notation "M12" z=>actualCrossPrimaryInternalIsoJan02 hs s cutF cutC η K a
  X1 X2 Y1 Y2 U1 U2 rX1 rX2 rY1 rY2 rC1 rC2 G1 G2 g12 z
local notation "M13" z=>actualCrossPrimaryInternalIsoJan02 hs s cutF cutC η K a
  X1 X3 Y1 Y3 U1 U3 rX1 rX3 rY1 rY3 rC1 rC3 G1 G3 g13 z
local notation "M24" z=>actualCrossPrimaryInternalIsoJan02 hs s cutF cutC η K a
  X2 X4 Y2 Y4 U2 U4 rX2 rX4 rY2 rY4 rC2 rC4 G2 G4 g24 z
local notation "M34" z=>actualCrossPrimaryInternalIsoJan02 hs s cutF cutC η K a
  X3 X4 Y3 Y4 U3 U4 rX3 rX4 rY3 rY4 rC3 rC4 G3 G4 g34 z

theorem actualCrossPrimaryInternalSquareJan02(z:ℂ):
    ActualOldPathShapeSquare432 (M12 z) (M13 z) (M24 z) (M34 z):=by
  unfold actualCrossPrimaryInternalIsoJan02 ActualOldColorPathLiftIso432.internal
  apply mul
  · apply mul
    · exact add (refl _) (stationaryC hG (actualExplicitProjectionRegionalSquareJan02
        hs Y1 Y2 Y3 Y4 cutF η K a rY1 rY2 rY3 rY4 1))
    · exact left (actualCrossPrimaryKTSquareJan02 hs s X1 X2 X3 X4 Y1 Y2 Y3 Y4 U1 U2 U3 U4 cutF cutC η K a rX1 rX2 rX3 rX4 rY1 rY2 rY3 rY4 rC1 rC2 rC3 rC4 G1 G2 G3 G4 g12 g13 g24 g34 hG z)
  · apply AF;intro i j p;rfl
local notation "ZProd12" z ζ ξ=>actualCorrectedSymCurrentProductIsoJan02
  hs s X1 X2 Y1 Y2 U1 U2 cutF cutC η K a rX1 rX2 rY1 rY2 rC1 rC2 G1 G2 g12 z z ζ ξ
local notation "ZProd13" z ζ ξ=>actualCorrectedSymCurrentProductIsoJan02
  hs s X1 X3 Y1 Y3 U1 U3 cutF cutC η K a rX1 rX3 rY1 rY3 rC1 rC3 G1 G3 g13 z z ζ ξ
local notation "ZProd24" z ζ ξ=>actualCorrectedSymCurrentProductIsoJan02
  hs s X2 X4 Y2 Y4 U2 U4 cutF cutC η K a rX2 rX4 rY2 rY4 rC2 rC4 G2 G4 g24 z z ζ ξ
local notation "ZProd34" z ζ ξ=>actualCorrectedSymCurrentProductIsoJan02
  hs s X3 X4 Y3 Y4 U3 U4 cutF cutC η K a rX3 rX4 rY3 rY4 rC3 rC4 G3 G4 g34 z z ζ ξ
local notation "ZInv12" z ζ ξ=>actualCorrectedSymCompressionResolventBetweenIsoJan02
  hs s X1 X2 Y1 Y2 U1 U2 cutF cutC η K a rX1 rX2 rY1 rY2 rC1 rC2 G1 G2 g12 z z ζ ξ
local notation "ZInv13" z ζ ξ=>actualCorrectedSymCompressionResolventBetweenIsoJan02
  hs s X1 X3 Y1 Y3 U1 U3 cutF cutC η K a rX1 rX3 rY1 rY3 rC1 rC3 G1 G3 g13 z z ζ ξ
local notation "ZInv24" z ζ ξ=>actualCorrectedSymCompressionResolventBetweenIsoJan02
  hs s X2 X4 Y2 Y4 U2 U4 cutF cutC η K a rX2 rX4 rY2 rY4 rC2 rC4 G2 G4 g24 z z ζ ξ
local notation "ZInv34" z ζ ξ=>actualCorrectedSymCompressionResolventBetweenIsoJan02
  hs s X3 X4 Y3 Y4 U3 U4 cutF cutC η K a rX3 rX4 rY3 rY4 rC3 rC4 G3 G4 g34 z z ζ ξ

/-- Same actual wave, distinct contour spectral values and
distinct read metadata at four corners. Shapes do not
depend on coefficients of the cell resolvent. -/
theorem actualCrossPrimarySpectralProductSquareJan02(z ζ1 ζ2 ζ3 ζ4:ℂ):
    ActualOldPathShapeSquare432 (ZProd12 z ζ1 ζ2) (ZProd13 z ζ1 ζ3)
      (ZProd24 z ζ2 ζ4) (ZProd34 z ζ3 ζ4):=by
  unfold actualCorrectedSymCurrentProductIsoJan02
  apply compressionProduct
  · intro i j p;rfl
  · exact actualExplicitProjectionRegionalSquareJan02 hs Y1 Y2 Y3 Y4 cutF η K a rY1 rY2 rY3 rY4 1
  · exact add (refl _) (stationaryC hG (actualExplicitProjectionRegionalSquareJan02
        hs Y1 Y2 Y3 Y4 cutF η K a rY1 rY2 rY3 rY4 1))
  · exact actualExplicitProjectionRegionalSquareJan02 (hs++[s]) U1 U2 U3 U4 cutC η K a rC1 rC2 rC3 rC4 s.L
  · intro i j p;rfl

theorem actualCrossPrimarySpectralResolventSquareJan02(z ζ1 ζ2 ζ3 ζ4:ℂ):
    ActualOldPathShapeSquare432 (ZInv12 z ζ1 ζ2) (ZInv13 z ζ1 ζ3)
      (ZInv24 z ζ2 ζ4) (ZInv34 z ζ3 ζ4):=by
  unfold actualCorrectedSymCompressionResolventBetweenIsoJan02 ActualOldColorPathLiftIso432.compressionInverse
  apply mul
  · intro i j p;rfl
  · exact series (fun n=>pow (actualCrossPrimarySpectralProductSquareJan02 hs s X1 X2 X3 X4 Y1 Y2 Y3 Y4 U1 U2 U3 U4 cutF cutC η K a rX1 rX2 rX3 rX4 rY1 rY2 rY3 rY4 rC1 rC2 rC3 rC4 G1 G2 G3 G4 g12 g13 g24 g34 hG z ζ1 ζ2 ζ3 ζ4) n)
      (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1)

end
end Step17Source.Occupied.Marked
