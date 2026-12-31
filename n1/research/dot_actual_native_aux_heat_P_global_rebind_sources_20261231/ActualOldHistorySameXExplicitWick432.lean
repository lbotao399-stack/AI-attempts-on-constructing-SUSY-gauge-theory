import ActualOldHistorySameXExplicitPathIso432

/-! Direct true old history KT/Wick/sharp ends/graph with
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
local notation "P0"=>actualOldHistoryCurrentP0432 hs X cutF η K a rX
local notation "Q0"=>actualOldHistoryCurrentP0432 hs X' cutF η K a rX'
local notation "B0"=>actualOldHistoryCurrentB432 hs X cutF η K a rX Gin
local notation "B1"=>actualOldHistoryCurrentB432 hs X' cutF η K a rX' Gin'
local notation "H0"=>actualOldHistoryCurrentH432 hs s Ustar cutC η K a rC
local notation "H1"=>actualOldHistoryCurrentH432 hs s Ustar' cutC η K a rC'

def actualOldHistoryKTExplicit432(z:ℂ):=
  actualColorKT S0 P0 B0 H0
    (actualOldHistoryCompressionResolventExplicitIso432 hs s X Ustar cutF cutC η K a rX rC Gin z 0) z

def actualOldHistoryKTBetweenIso432(z w:ℂ):
    ActualOldColorPathLiftIso432
      (actualOldHistoryKTExplicit432 hs s X Ustar cutF cutC η K a rX rC Gin z)
      (actualOldHistoryKTExplicit432 hs s X' Ustar' cutF cutC η K a rX' rC' Gin' w):=
  let uS:ActualOldColorPathLiftIso432 S0 S1:=⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
  let uP:=actualOldHistoryBandProjectionIso432 hs X X' cutF η K a rX rX' 1
  let uB:ActualOldColorPathLiftIso432 B0 B1:=(ActualOldColorPathLiftIso432.refl _).add (uG.stationaryC uP)
  let uH:=actualOldHistoryBandProjectionIso432 (hs++[s]) Ustar Ustar' cutC η K a rC rC' s.L
  ActualOldColorPathLiftIso432.KT uS uP uB uH
    (actualOldHistoryCompressionResolventBetweenIso432 hs s X X' Ustar Ustar' cutF cutC η K a
      rX rX' rC rC' Gin Gin' uG z w 0 0) z w

def actualOldHistoryWickRawExplicit432(z:ℂ):ActualPhysicalWickPrimitiveBank N M Read:=
  actualBuildPhysicalWickPrimitives S0 B0 P0 H0
    (actualOldHistoryKTExplicit432 hs s X Ustar cutF cutC η K a rX rC Gin z) z

def actualOldHistoryParticleBetweenIso432(z w:ℂ):
    ActualOldColorPathLiftIso432
      (actualOldHistoryWickRawExplicit432 hs s X Ustar cutF cutC η K a rX rC Gin z).Ep
      (actualOldHistoryWickRawExplicit432 hs s X' Ustar' cutF cutC η K a rX' rC' Gin' w).Ep:=
  ActualOldColorPathLiftIso432.particle ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
    (actualOldHistoryKTBetweenIso432 hs s X X' Ustar Ustar' cutF cutC η K a rX rX' rC rC' Gin Gin' uG z w) z w

def actualOldHistoryHoleBetweenIso432(z w:ℂ):
    ActualOldColorPathLiftIso432
      (actualOldHistoryWickRawExplicit432 hs s X Ustar cutF cutC η K a rX rC Gin z).Eh
      (actualOldHistoryWickRawExplicit432 hs s X' Ustar' cutF cutC η K a rX' rC' Gin' w).Eh:=
  let uS:ActualOldColorPathLiftIso432 S0 S1:=⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
  let uP:=actualOldHistoryBandProjectionIso432 hs X X' cutF η K a rX rX' 1
  let uB:ActualOldColorPathLiftIso432 B0 B1:=(ActualOldColorPathLiftIso432.refl _).add (uG.stationaryC uP)
  let uH:=actualOldHistoryBandProjectionIso432 (hs++[s]) Ustar Ustar' cutC η K a rC rC' s.L
  ActualOldColorPathLiftIso432.hole uS uB uH
    (actualOldHistoryKTBetweenIso432 hs s X X' Ustar Ustar' cutF cutC η K a rX rX' rC rC' Gin Gin' uG z w) z w

variable (Vs:Paper.GaugeField N)(rVs:(Paper.Lattice N×Fin 4)→List Read)
def actualOldHistorySharpWickExplicit432(z:ℂ):ActualPhysicalWickPrimitiveBank N M Read:=
  let raw:=actualOldHistoryWickRawExplicit432 hs s X Ustar cutF cutC η K a rX rC Gin z
  let flat:=actualOldHistoryWickRawExplicit432 hs s (fun _=>1) (fun _=>1)
    cutF cutC η K a rX rC (Gin.scale 0) 0
  let epIso:=actualOldHistoryParticleBetweenIso432 hs s X (fun _=>1) Ustar (fun _=>1)
    cutF cutC η K a rX rX rC rC Gin (Gin.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z 0
  let ehIso:=actualOldHistoryHoleBetweenIso432 hs s X (fun _=>1) Ustar (fun _=>1)
    cutF cutC η K a rX rX rC rC Gin (Gin.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z 0
  let ep:=actualGroupedEndDifference raw.Ep flat.Ep epIso.shape
    (fun i=>actualSmoothRoot s.L i.1) X rX a
  let eh:=actualGroupedEndDifference raw.Eh flat.Eh ehIso.shape Prod.fst X rX a
  let P1:=actualOldHistoryCurrentP1432 hs Vs cutF η K a rVs
  {raw with P:=P1,Pc:=ActualCountableColorPath.one.add (P1.scale (-1)),
    Ep:=(actualOldHistoryFreeParticleEndBank432 hs s X cutF rX a).add ep,
    Eh:=(actualOldHistoryFreeHoleEndBank432 hs s X cutF rX a).add eh}

def actualOldHistoryGraphRawExplicit432
    (Gout:ActualCountableColorPath (SpinSite M) (SpinSite M) Read)(z:ℂ):=
  actualColorOutputGraph S0 H0 (actualColorStationaryC Gout H0)
    (actualOldHistoryKTExplicit432 hs s X Ustar cutF cutC η K a rX rC Gin z) z

def actualOldHistoryGraphExplicit432
    (Gout:ActualCountableColorPath (SpinSite M) (SpinSite M) Read)(z:ℂ):=
  let raw:=actualOldHistoryGraphRawExplicit432 hs s X Ustar cutF cutC η K a rX rC Gin Gout z
  let flat:=actualOldHistoryGraphRawExplicit432 hs s (fun _=>1) (fun _=>1)
    cutF cutC η K a rX rC (Gin.scale 0) (Gout.scale 0) 0
  let uS:ActualOldColorPathLiftIso432 S0 (actualOldHistoryCurrentS432 s (fun _=>1) cutF a rX):=
    ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
  let uH:=actualOldHistoryBandProjectionIso432 (hs++[s]) Ustar (fun _=>1) cutC η K a rC rC s.L
  let uC:=ActualOldColorPathLiftIso432.stationaryC
    (G:=Gout) (G':=Gout.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ uH
  let uKT:=actualOldHistoryKTBetweenIso432 hs s X (fun _=>1) Ustar (fun _=>1)
    cutF cutC η K a rX rX rC rC Gin (Gin.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z 0
  let u:=ActualOldColorPathLiftIso432.graph uS uH uC uKT z 0
  actualColorGroupedOutputGraph raw flat u.shape s.L Ustar rC a

def actualOldHistoryContourExplicit432(z:ℂ):ActualRootContourPathFamily (SpinCompression N M) Read where
  bank ζ:=actualOldHistoryCompressionResolventExplicitIso432 hs s X Ustar cutF cutC η K a rX rC Gin z ζ
  sameShape ζ:=(actualOldHistoryCompressionResolventBetweenIso432 hs s X X Ustar Ustar
    cutF cutC η K a rX rX rC rC Gin Gin (ActualOldColorPathLiftIso432.refl Gin) z z 0 ζ).shape

end Step17Source.Occupied.Marked
