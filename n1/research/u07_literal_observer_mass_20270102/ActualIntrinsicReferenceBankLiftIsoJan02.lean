import ActualCorrectedSymmetricWickJan02
import B7ActualOldResolvedWickSiteCommonExternalFiber432

/-! Actual original cross-sample/reference label grammar
transport. Use numbered recursive power/series lift-isos,
NOT rfl through variable powers of different numeric banks.
Read maps, mask and sampled values may differ. No coefficient
equality is asserted. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
noncomputable section
variable {N M:ℕ+}{Read:Type}
structure ActualIntrinsicWickLiftIsoJan02
    (A B:ActualPhysicalWickPrimitiveBank N M Read) where
  Pplus:ActualOldColorPathLiftIso432 A.Pplus B.Pplus
  J:ActualOldColorPathLiftIso432 A.J B.J
  Pminus:ActualOldColorPathLiftIso432 A.Pminus B.Pminus
  P:ActualOldColorPathLiftIso432 A.P B.P
  Pc:ActualOldColorPathLiftIso432 A.Pc B.Pc
  M0:ActualOldColorPathLiftIso432 A.M0 B.M0
  Mc:ActualOldColorPathLiftIso432 A.Mc B.Mc
  Ep:ActualOldColorPathLiftIso432 A.Ep B.Ep
  Eh:ActualOldColorPathLiftIso432 A.Eh B.Eh

variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (X X' F F' Vs Vs':Paper.GaugeField N)(U U':Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rX rX' rF rF' rVs rVs':(Paper.Lattice N×Fin 4)→List Read)
variable (rC rC':(Paper.Lattice M×Fin 4)→List Read)
variable (Gin Gin':ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
variable (uG:ActualOldColorPathLiftIso432 Gin Gin')
local notation "S0"=>actualOldHistoryCurrentS432 s X cutF a rX
local notation "S1"=>actualOldHistoryCurrentS432 s X' cutF a rX'
local notation "P0"=>actualOldHistorySymCurrentP0432 hs F cutF η K a rF
local notation "P1"=>actualOldHistorySymCurrentP0432 hs F' cutF η K a rF'
local notation "B0"=>actualOldHistorySymCurrentB432 hs F cutF η K a rF Gin
local notation "B1"=>actualOldHistorySymCurrentB432 hs F' cutF η K a rF' Gin'
local notation "H0"=>actualOldHistorySymCurrentH432 hs s U cutC η K a rC
local notation "H1"=>actualOldHistorySymCurrentH432 hs s U' cutC η K a rC'
local notation "W0" z=>actualCorrectedSymSharpWickExplicitJan02 hs s X F U cutF cutC η K a
  rX rF rC Gin Vs rVs z
local notation "W1" z=>actualCorrectedSymSharpWickExplicitJan02 hs s X' F' U' cutF cutC η K a
  rX' rF' rC' Gin' Vs' rVs' z
local notation "uKT" z w=>actualCorrectedSymKTBetweenIsoJan02 hs s X X' F F' U U'
  cutF cutC η K a rX rX' rF rF' rC rC' Gin Gin' uG z w

/-- All nine actual sharp Wick source label grammars. P/Pc
are the independent actual repaired reference Vs projection,
not the F projection in compression. Ep/Eh are exact
free-plus-grouped-difference; the grouped path/lift is the
raw path, so the original raw iso transports the full label. -/
def actualIntrinsicSharpWickCrossSampleIsoJan02(z w:ℂ):
    ActualIntrinsicWickLiftIsoJan02 (W0 z) (W1 w):=
  let uS:ActualOldColorPathLiftIso432 S0 S1:=⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
  let uP:=actualOldHistorySymmetricProjectionIso432 hs F F' cutF η K a rF rF' 1
  let uB:ActualOldColorPathLiftIso432 B0 B1:=(ActualOldColorPathLiftIso432.refl _).add (uG.stationaryC uP)
  let uV:=actualOldHistorySymmetricProjectionIso432 hs Vs Vs' cutF η K a rVs rVs' 1
  let uM:=ActualOldColorPathLiftIso432.internal uS uB (uKT z w) z w
  let uEp:=actualCorrectedSymParticleBetweenIsoJan02 hs s X X' F F' U U' cutF cutC η K a
    rX rX' rF rF' rC rC' Gin Gin' uG z w
  let uEh:=actualCorrectedSymHoleBetweenIsoJan02 hs s X X' F F' U U' cutF cutC η K a
    rX rX' rF rF' rC rC' Gin Gin' uG z w
  {Pplus:=ActualOldColorPathLiftIso432.refl _,
   J:=ActualOldColorPathLiftIso432.refl _,
   Pminus:=ActualOldColorPathLiftIso432.refl _,
   P:=uV,
   Pc:=(ActualOldColorPathLiftIso432.refl _).add (uV.scale (-1) (-1)),
   M0:=uM,
   Mc:=(ActualOldColorPathLiftIso432.refl _).add (uM.scale (-1) (-1)),
   Ep:={shape:=fun i j=>Equiv.sumCongr (Equiv.refl _) (uEp.shape i j),
        lift:=by intro i j p;rcases p with p|p
                 · rfl
                 · exact uEp.lift i j p},
   Eh:={shape:=fun i j=>Equiv.sumCongr (Equiv.refl _) (uEh.shape i j),
        lift:=by intro i j p;rcases p with p|p
                 · rfl
                 · exact uEh.lift i j p}}

variable (Gout Gout':ActualCountableColorPath (SpinSite M) (SpinSite M) Read)
variable (uGo:ActualOldColorPathLiftIso432 Gout Gout')

/-- Full grouped graph uses original raw label shape. Keep
actual output Gout lift iso independent of its numeric values. -/
def actualIntrinsicGraphCrossSampleIsoJan02(z w:ℂ):
    ActualOldColorPathLiftIso432
      (actualCorrectedSymGraphExplicitJan02 hs s X F U cutF cutC η K a rX rF rC Gin Gout z)
      (actualCorrectedSymGraphExplicitJan02 hs s X' F' U' cutF cutC η K a rX' rF' rC' Gin' Gout' w):=
  let uS:ActualOldColorPathLiftIso432 S0 S1:=⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
  let uH:=actualOldHistorySymmetricProjectionIso432 (hs++[s]) U U' cutC η K a rC rC' s.L
  let ug:=ActualOldColorPathLiftIso432.graph uS uH (uGo.stationaryC uH) (uKT z w) z w
  ⟨ug.shape,ug.lift⟩

/-- Actual same frozen root contour label at ζ=0. Keep both
actual complex waves and original numbered resolvent powers. -/
def actualIntrinsicContourCrossSampleIsoJan02(z w:ℂ):
    ActualOldColorPathLiftIso432
      ((actualCorrectedSymContourExplicitJan02 hs s X F U cutF cutC η K a rX rF rC Gin z).bank 0)
      ((actualCorrectedSymContourExplicitJan02 hs s X' F' U' cutF cutC η K a rX' rF' rC' Gin' w).bank 0):=
  actualCorrectedSymCompressionResolventBetweenIsoJan02 hs s X X' F F' U U'
    cutF cutC η K a rX rX' rF rF' rC rC' Gin Gin' uG z w 0 0

section Keep
variable {A B:ActualPhysicalWickPrimitiveBank N M Read}
variable (u:ActualIntrinsicWickLiftIsoJan02 A B)(K0:ActualOldWickSiteCommonKeep432 A)

/-- Same original spin-zero site common finite keep mapped
via the actual explicit compositional path isomorphism. -/
def actualIntrinsicWickKeepCrossSampleJan02:ActualOldWickSiteCommonKeep432 B where
  Pplus x y:=(K0.Pplus x y).map ((u.Pplus.shape _ _).toEmbedding)
  J x y:=(K0.J x y).map ((u.J.shape _ _).toEmbedding)
  Pminus x y:=(K0.Pminus x y).map ((u.Pminus.shape _ _).toEmbedding)
  P x y:=(K0.P x y).map ((u.P.shape _ _).toEmbedding)
  Pc x y:=(K0.Pc x y).map ((u.Pc.shape _ _).toEmbedding)
  M0 x y:=(K0.M0 x y).map ((u.M0.shape _ _).toEmbedding)
  Mc x y:=(K0.Mc x y).map ((u.Mc.shape _ _).toEmbedding)
  Ep x y:=(K0.Ep x y).map ((u.Ep.shape _ _).toEmbedding)
  Eh x y:=(K0.Eh x y).map ((u.Eh.shape _ _).toEmbedding)
end Keep
end
end Step17Source.Occupied.Marked
