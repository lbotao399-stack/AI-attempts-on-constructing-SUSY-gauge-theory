import ActualOldHistorySymmetricSameXExplicitPathIso432

/-! Direct true old chosen FINAL symmetry extension KT/Wick/sharp ends/graph with
explicit inductive actual raw-flat path lift isomorphism.
No rfl across dependency-indexed pow/series. Same actual
S/P0(X), B and P1(Vs), one own compression and direct
free end rows; coefficient formulas unchanged. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{Read:Type}
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (X X':Paper.GaugeField N)(Ustar Ustar':Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rX rX':(Paper.Lattice N×Fin 4)→List Read)
variable (rC rC':(Paper.Lattice M×Fin 4)→List Read)
variable (Gin Gin':ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
variable (uG:ActualOldColorPathLiftIso432 Gin Gin')
local notation "S0"=>actualOldHistoryCurrentS432 s X cutF a rX
local notation "S1"=>actualOldHistoryCurrentS432 s X' cutF a rX'
local notation "P0"=>actualOldHistorySymCurrentP0432 hs X cutF η K a rX
local notation "Q0"=>actualOldHistorySymCurrentP0432 hs X' cutF η K a rX'
local notation "B0"=>actualOldHistorySymCurrentB432 hs X cutF η K a rX Gin
local notation "B1"=>actualOldHistorySymCurrentB432 hs X' cutF η K a rX' Gin'
local notation "H0"=>actualOldHistorySymCurrentH432 hs s Ustar cutC η K a rC
local notation "H1"=>actualOldHistorySymCurrentH432 hs s Ustar' cutC η K a rC'

def actualOldHistorySymKTExplicit432(z:ℂ):=
  actualColorKT S0 P0 B0 H0
    (actualOldHistorySymCompressionResolventExplicitIso432 hs s X Ustar cutF cutC η K a rX rC Gin z 0) z

def actualOldHistorySymKTBetweenIso432(z w:ℂ):
    ActualOldColorPathLiftIso432
      (actualOldHistorySymKTExplicit432 hs s X Ustar cutF cutC η K a rX rC Gin z)
      (actualOldHistorySymKTExplicit432 hs s X' Ustar' cutF cutC η K a rX' rC' Gin' w):=
  let uS:ActualOldColorPathLiftIso432 S0 S1:=⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
  let uP:=actualOldHistorySymmetricProjectionIso432 hs X X' cutF η K a rX rX' 1
  let uB:ActualOldColorPathLiftIso432 B0 B1:=(ActualOldColorPathLiftIso432.refl _).add (uG.stationaryC uP)
  let uH:=actualOldHistorySymmetricProjectionIso432 (hs++[s]) Ustar Ustar' cutC η K a rC rC' s.L
  ActualOldColorPathLiftIso432.KT uS uP uB uH
    (actualOldHistorySymCompressionResolventBetweenIso432 hs s X X' Ustar Ustar' cutF cutC η K a
      rX rX' rC rC' Gin Gin' uG z w 0 0) z w

def actualOldHistorySymWickRawExplicit432(z:ℂ):ActualPhysicalWickPrimitiveBank N M Read:=
  actualBuildPhysicalWickPrimitives S0 B0 P0 H0
    (actualOldHistorySymKTExplicit432 hs s X Ustar cutF cutC η K a rX rC Gin z) z

def actualOldHistorySymParticleBetweenIso432(z w:ℂ):
    ActualOldColorPathLiftIso432
      (actualOldHistorySymWickRawExplicit432 hs s X Ustar cutF cutC η K a rX rC Gin z).Ep
      (actualOldHistorySymWickRawExplicit432 hs s X' Ustar' cutF cutC η K a rX' rC' Gin' w).Ep:=
  ActualOldColorPathLiftIso432.particle ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
    (actualOldHistorySymKTBetweenIso432 hs s X X' Ustar Ustar' cutF cutC η K a rX rX' rC rC' Gin Gin' uG z w) z w

def actualOldHistorySymHoleBetweenIso432(z w:ℂ):
    ActualOldColorPathLiftIso432
      (actualOldHistorySymWickRawExplicit432 hs s X Ustar cutF cutC η K a rX rC Gin z).Eh
      (actualOldHistorySymWickRawExplicit432 hs s X' Ustar' cutF cutC η K a rX' rC' Gin' w).Eh:=
  let uS:ActualOldColorPathLiftIso432 S0 S1:=⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
  let uP:=actualOldHistorySymmetricProjectionIso432 hs X X' cutF η K a rX rX' 1
  let uB:ActualOldColorPathLiftIso432 B0 B1:=(ActualOldColorPathLiftIso432.refl _).add (uG.stationaryC uP)
  let uH:=actualOldHistorySymmetricProjectionIso432 (hs++[s]) Ustar Ustar' cutC η K a rC rC' s.L
  ActualOldColorPathLiftIso432.hole uS uB uH
    (actualOldHistorySymKTBetweenIso432 hs s X X' Ustar Ustar' cutF cutC η K a rX rX' rC rC' Gin Gin' uG z w) z w

variable (Vs:Paper.GaugeField N)(rVs:(Paper.Lattice N×Fin 4)→List Read)
def actualOldHistorySymSharpWickExplicit432(z:ℂ):ActualPhysicalWickPrimitiveBank N M Read:=
  let raw:=actualOldHistorySymWickRawExplicit432 hs s X Ustar cutF cutC η K a rX rC Gin z
  let flat:=actualOldHistorySymWickRawExplicit432 hs s (fun _=>1) (fun _=>1)
    cutF cutC η K a rX rC (Gin.scale 0) 0
  let epIso:=actualOldHistorySymParticleBetweenIso432 hs s X (fun _=>1) Ustar (fun _=>1)
    cutF cutC η K a rX rX rC rC Gin (Gin.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z 0
  let ehIso:=actualOldHistorySymHoleBetweenIso432 hs s X (fun _=>1) Ustar (fun _=>1)
    cutF cutC η K a rX rX rC rC Gin (Gin.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z 0
  let ep:=actualGroupedEndDifference raw.Ep flat.Ep epIso.shape
    (fun i=>actualSmoothRoot s.L i.1) X rX a
  let eh:=actualGroupedEndDifference raw.Eh flat.Eh ehIso.shape Prod.fst X rX a
  let P1:=actualOldHistorySymCurrentP1432 hs Vs cutF η K a rVs
  {raw with P:=P1,Pc:=ActualCountableColorPath.one.add (P1.scale (-1)),
    Ep:=(actualOldHistoryFreeParticleEndBank432 hs s X cutF rX a).add ep,
    Eh:=(actualOldHistoryFreeHoleEndBank432 hs s X cutF rX a).add eh}

def actualOldHistorySymGraphRawExplicit432
    (Gout:ActualCountableColorPath (SpinSite M) (SpinSite M) Read)(z:ℂ):=
  actualColorOutputGraph S0 H0 (actualColorStationaryC Gout H0)
    (actualOldHistorySymKTExplicit432 hs s X Ustar cutF cutC η K a rX rC Gin z) z

def actualOldHistorySymGraphExplicit432
    (Gout:ActualCountableColorPath (SpinSite M) (SpinSite M) Read)(z:ℂ):=
  let raw:=actualOldHistorySymGraphRawExplicit432 hs s X Ustar cutF cutC η K a rX rC Gin Gout z
  let flat:=actualOldHistorySymGraphRawExplicit432 hs s (fun _=>1) (fun _=>1)
    cutF cutC η K a rX rC (Gin.scale 0) (Gout.scale 0) 0
  let uS:ActualOldColorPathLiftIso432 S0 (actualOldHistoryCurrentS432 s (fun _=>1) cutF a rX):=
    ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
  let uH:=actualOldHistorySymmetricProjectionIso432 (hs++[s]) Ustar (fun _=>1) cutC η K a rC rC s.L
  let uC:=ActualOldColorPathLiftIso432.stationaryC
    (G:=Gout) (G':=Gout.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ uH
  let uKT:=actualOldHistorySymKTBetweenIso432 hs s X (fun _=>1) Ustar (fun _=>1)
    cutF cutC η K a rX rX rC rC Gin (Gin.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z 0
  let u:=ActualOldColorPathLiftIso432.graph uS uH uC uKT z 0
  actualColorGroupedOutputGraph raw flat u.shape s.L Ustar rC a

def actualOldHistorySymContourExplicit432(z:ℂ):ActualRootContourPathFamily (SpinCompression N M) Read where
  bank ζ:=actualOldHistorySymCompressionResolventExplicitIso432 hs s X Ustar cutF cutC η K a rX rC Gin z ζ
  sameShape ζ:=(actualOldHistorySymCompressionResolventBetweenIso432 hs s X X Ustar Ustar
    cutF cutC η K a rX rX rC rC Gin Gin (ActualOldColorPathLiftIso432.refl Gin) z z 0 ζ).shape

end Step17Source.Occupied.Marked
