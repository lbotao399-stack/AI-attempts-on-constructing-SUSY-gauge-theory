import ActualCrossPrimarySharpWickNumericJan02
import ActualCorrectedSymGraphShapeReadJan02

/-! Actual output graph read metadata and grouped raw/flat
subtraction on the true coarse integer quotient of a lifted
path. Keep the same actual generated out state, not a newly
fitted value or zero label deletion. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open ActualOldColorPathLiftIso432 ActualOldPathShapeSquare432
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{Read:Type}
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (X X' F F':Paper.GaugeField N)(U U':Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rX rX' rF rF':(Paper.Lattice N×Fin 4)→List Read)
variable (rC rC':(Paper.Lattice M×Fin 4)→List Read)
variable (G G':ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
variable (O O':ActualCountableColorPath (SpinSite M) (SpinSite M) Read)
variable (g:ActualOldColorPathLiftIso432 G G')(o:ActualOldColorPathLiftIso432 O O')

/-- Lift isomorphism with independent genuine physical read
maps, on original raw output graph before flat subtraction. -/
def actualCrossPrimaryRawGraphIsoJan02(z w:ℂ):
    ActualOldColorPathLiftIso432
      (actualCorrectedSymGraphRawExplicitJan02 hs s X F U cutF cutC η K a rX rF rC G O z)
      (actualCorrectedSymGraphRawExplicitJan02 hs s X' F' U' cutF cutC η K a rX' rF' rC' G' O' w):=
  let S:ActualOldColorPathLiftIso432 (actualOldHistoryCurrentS432 s X cutF a rX)
    (actualOldHistoryCurrentS432 s X' cutF a rX'):=⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
  let H:=actualOldHistorySymmetricProjectionIso432 (hs++[s]) U U' cutC η K a rC rC' s.L
  let KT:=actualCorrectedSymKTBetweenIsoJan02 hs s X X' F F' U U' cutF cutC η K a
    rX rX' rF rF' rC rC' G G' g z w
  ActualOldColorPathLiftIso432.graph S H (o.stationaryC H) KT z w

variable (hg:g.SameNumerical)(ho:o.SameNumerical)

theorem actualRawGraphReadMetadataJan02(z:ℂ):
    (actualCrossPrimaryRawGraphIsoJan02 hs s X X F F U U cutF cutC η K a
      rX rX' rF rF' rC rC' G G' O O' g o z z).SameNumerical:=by
  unfold actualCrossPrimaryRawGraphIsoJan02 ActualOldColorPathLiftIso432.graph
  have hH:=actualHistoryProjectionReadMetadataJan02 (hs++[s]) U cutC η K a rC rC' s.L
  have hKT:=actualKTReadMetadataJan02 hs s X F U cutF cutC η K a
    rX rX' rF rF' rC rC' G G' g hg z
  apply numerical_add
  · apply numerical_scale
    apply numerical_mul
    · apply numerical_mul
      · exact numerical_right _ hKT
      · apply numerical_AG;intro i j p;rfl
    · exact hH
  · exact numerical_scale _ (numerical_stationaryC o _ ho hH) (-1)

local notation "e0"=>(⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:
  ActualOldColorPathLiftIso432 G (G.scale 0))
local notation "e1"=>(⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:
  ActualOldColorPathLiftIso432 G' (G'.scale 0))
local notation "o0"=>(⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:
  ActualOldColorPathLiftIso432 O (O.scale 0))
local notation "o1"=>(⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:
  ActualOldColorPathLiftIso432 O' (O'.scale 0))
local notation "Raw" z=>actualCrossPrimaryRawGraphIsoJan02 hs s X X F F U U
  cutF cutC η K a rX rX' rF rF' rC rC' G G' O O' g o z z
local notation "RF" z=>actualCrossPrimaryRawGraphIsoJan02 hs s X (fun _=>1) F (fun _=>1) U (fun _=>1)
  cutF cutC η K a rX rX rF rF rC rC G (G.scale 0) O (O.scale 0) e0 o0 z 0
local notation "RF'" z=>actualCrossPrimaryRawGraphIsoJan02 hs s X (fun _=>1) F (fun _=>1) U (fun _=>1)
  cutF cutC η K a rX' rX' rF' rF' rC' rC' G' (G'.scale 0) O' (O'.scale 0) e1 o1 z 0
local notation "Flat"=>actualCrossPrimaryRawGraphIsoJan02 hs s (fun _=>1) (fun _=>1)
  (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) cutF cutC η K a rX rX' rF rF' rC rC'
  (G.scale 0) (G'.scale 0) (O.scale 0) (O'.scale 0) (g.scale 0 0) (o.scale 0 0) 0 0

theorem actualRawGraphMetadataFlatSquareJan02(z:ℂ):
    ActualOldPathShapeSquare432 (Raw z) (RF z) (RF' z) Flat:=by
  unfold actualCrossPrimaryRawGraphIsoJan02 ActualOldColorPathLiftIso432.graph
  have hH:=actualExplicitProjectionRegionalSquareJan02 (hs++[s]) U U (fun _=>1) (fun _=>1)
    cutC η K a rC rC' rC rC' s.L
  have hKT:=actualKTMetadataSquareJan02 hs s X F U cutF cutC η K a
    rX rX' rF rF' rC rC' G G' g z
  apply add
  · apply scale
    apply mul
    · apply mul
      · exact right hKT
      · apply AG;intro i j p;rfl
    · exact hH
  · apply scale
    apply stationaryC
    · intro i j p;rfl
    · exact hH

theorem actualGroupedGraphReadMetadataJan02(z:ℂ):
    (⟨(Raw z).shape,(Raw z).lift⟩:ActualOldColorPathLiftIso432
      (actualCorrectedSymGraphExplicitJan02 hs s X F U cutF cutC η K a rX rF rC G O z)
      (actualCorrectedSymGraphExplicitJan02 hs s X F U cutF cutC η K a rX' rF' rC' G' O' z)).SameNumerical:=by
  intro i j p
  let q:=(Raw z).shape i j p
  have hRaw:=actualRawGraphReadMetadataJan02 hs s X F U cutF cutC η K a
    rX rX' rF rF' rC rC' G G' O O' g o hg ho z i j p
  have hFlat:=actualRawGraphReadMetadataJan02 hs s (fun _=>1) (fun _=>1) (fun _=>1)
    cutF cutC η K a rX rX' rF rF' rC rC' (G.scale 0) (G'.scale 0) (O.scale 0) (O'.scale 0)
    (g.scale 0 0) (o.scale 0 0) (numerical_scale g hg 0) (numerical_scale o ho 0) 0 i j ((RF z).shape i j p)
  have hSq:=actualRawGraphMetadataFlatSquareJan02 hs s X F U cutF cutC η K a
    rX rX' rF rF' rC rC' G G' O O' g o z i j p
  rw [hSq] at hFlat
  unfold actualCorrectedSymGraphExplicitJan02 actualColorGroupedOutputGraph
  rw [hRaw,hFlat,(Raw z).lift i j p]

section FourCorners

variable {N' M':ℕ+}{R:Type}
variable (hh:List ActualSmoothOccupiedStep)(ss:ActualSmoothOccupiedStep)
variable (X1 X2 X3 X4 Y1 Y2 Y3 Y4:Paper.GaugeField N')
variable (U1 U2 U3 U4:Paper.GaugeField M')
variable (cF:Paper.Lattice N')(cC:Paper.Lattice M')(eta kappa a0:ℝ)
variable (x1 x2 x3 x4 f1 f2 f3 f4:(Paper.Lattice N'×Fin 4)→List R)
variable (c1 c2 c3 c4:(Paper.Lattice M'×Fin 4)→List R)
variable (G1 G2 G3 G4:ActualCountableColorPath (SpinSite N') (SpinSite N') R)
variable (O1 O2 O3 O4:ActualCountableColorPath (SpinSite M') (SpinSite M') R)
variable (g12:ActualOldColorPathLiftIso432 G1 G2)(g13:ActualOldColorPathLiftIso432 G1 G3)
variable (g24:ActualOldColorPathLiftIso432 G2 G4)(g34:ActualOldColorPathLiftIso432 G3 G4)
variable (o12:ActualOldColorPathLiftIso432 O1 O2)(o13:ActualOldColorPathLiftIso432 O1 O3)
variable (o24:ActualOldColorPathLiftIso432 O2 O4)(o34:ActualOldColorPathLiftIso432 O3 O4)
variable (hg4:ActualOldPathShapeSquare432 g12 g13 g24 g34)
variable (ho4:ActualOldPathShapeSquare432 o12 o13 o24 o34)
local notation "Graph12" z=>actualCrossPrimaryRawGraphIsoJan02 hh ss X1 X2 Y1 Y2 U1 U2
  cF cC eta kappa a0 x1 x2 f1 f2 c1 c2 G1 G2 O1 O2 g12 o12 z z
local notation "Graph13" z=>actualCrossPrimaryRawGraphIsoJan02 hh ss X1 X3 Y1 Y3 U1 U3
  cF cC eta kappa a0 x1 x3 f1 f3 c1 c3 G1 G3 O1 O3 g13 o13 z z
local notation "Graph24" z=>actualCrossPrimaryRawGraphIsoJan02 hh ss X2 X4 Y2 Y4 U2 U4
  cF cC eta kappa a0 x2 x4 f2 f4 c2 c4 G2 G4 O2 O4 g24 o24 z z
local notation "Graph34" z=>actualCrossPrimaryRawGraphIsoJan02 hh ss X3 X4 Y3 Y4 U3 U4
  cF cC eta kappa a0 x3 x4 f3 f4 c3 c4 G3 G4 O3 O4 g34 o34 z z

theorem actualCrossPrimaryRawGraphSquareJan02(z:ℂ):
    ActualOldPathShapeSquare432 (Graph12 z) (Graph13 z) (Graph24 z) (Graph34 z):=by
  unfold actualCrossPrimaryRawGraphIsoJan02 ActualOldColorPathLiftIso432.graph
  have hH:=actualExplicitProjectionRegionalSquareJan02 (hh++[ss]) U1 U2 U3 U4 cC eta kappa a0
    c1 c2 c3 c4 ss.L
  have hKT:=actualCrossPrimaryKTSquareJan02 hh ss X1 X2 X3 X4 Y1 Y2 Y3 Y4 U1 U2 U3 U4
    cF cC eta kappa a0 x1 x2 x3 x4 f1 f2 f3 f4 c1 c2 c3 c4 G1 G2 G3 G4 g12 g13 g24 g34 hg4 z
  apply add
  · apply scale
    apply mul
    · apply mul
      · exact right hKT
      · apply AG;intro i j p;rfl
    · exact hH
  · exact scale (stationaryC ho4 hH) (-1) (-1) (-1) (-1)
end FourCorners

end
end Step17Source.Occupied.Marked
