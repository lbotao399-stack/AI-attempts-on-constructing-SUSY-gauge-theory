import ActualCorrectedSymmetricCompressionJan02

/-! Exact original symmetric path labels, corrected split compatible F and raw X. Native replay pending. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{Read:Type}
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (X X' F F':Paper.GaugeField N)(Ustar Ustar':Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rX rX' rF rF':(Paper.Lattice N×Fin 4)→List Read)
variable (rC rC':(Paper.Lattice M×Fin 4)→List Read)
variable (Gin Gin':ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
variable (uG:ActualOldColorPathLiftIso432 Gin Gin')
local notation "S0"=>actualOldHistoryCurrentS432 s X cutF a rX
local notation "S1"=>actualOldHistoryCurrentS432 s X' cutF a rX'
local notation "P0"=>actualOldHistorySymCurrentP0432 hs F cutF η K a rF
local notation "Q0"=>actualOldHistorySymCurrentP0432 hs F' cutF η K a rF'
local notation "B0"=>actualOldHistorySymCurrentB432 hs F cutF η K a rF Gin
local notation "B1"=>actualOldHistorySymCurrentB432 hs F' cutF η K a rF' Gin'
local notation "H0"=>actualOldHistorySymCurrentH432 hs s Ustar cutC η K a rC
local notation "H1"=>actualOldHistorySymCurrentH432 hs s Ustar' cutC η K a rC'

def actualCorrectedSymKTExplicitJan02(z:ℂ):=
  actualColorKT S0 P0 B0 H0
    (actualCorrectedSymCompressionResolventExplicitIsoJan02 hs s X F Ustar cutF cutC η K a rX rF rC Gin z 0) z

def actualCorrectedSymKTBetweenIsoJan02(z w:ℂ):
    ActualOldColorPathLiftIso432
      (actualCorrectedSymKTExplicitJan02 hs s X F Ustar cutF cutC η K a rX rF rC Gin z)
      (actualCorrectedSymKTExplicitJan02 hs s X' F' Ustar' cutF cutC η K a rX' rF' rC' Gin' w):=
  let uS:ActualOldColorPathLiftIso432 S0 S1:=⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
  let uP:=actualOldHistorySymmetricProjectionIso432 hs F F' cutF η K a rF rF' 1
  let uB:ActualOldColorPathLiftIso432 B0 B1:=(ActualOldColorPathLiftIso432.refl _).add (uG.stationaryC uP)
  let uH:=actualOldHistorySymmetricProjectionIso432 (hs++[s]) Ustar Ustar' cutC η K a rC rC' s.L
  ActualOldColorPathLiftIso432.KT uS uP uB uH
    (actualCorrectedSymCompressionResolventBetweenIsoJan02 hs s X X' F F' Ustar Ustar' cutF cutC η K a
      rX rX' rF rF' rC rC' Gin Gin' uG z w 0 0) z w

def actualCorrectedSymWickRawExplicitJan02(z:ℂ):ActualPhysicalWickPrimitiveBank N M Read:=
  actualBuildPhysicalWickPrimitives S0 B0 P0 H0
    (actualCorrectedSymKTExplicitJan02 hs s X F Ustar cutF cutC η K a rX rF rC Gin z) z

def actualCorrectedSymParticleBetweenIsoJan02(z w:ℂ):
    ActualOldColorPathLiftIso432
      (actualCorrectedSymWickRawExplicitJan02 hs s X F Ustar cutF cutC η K a rX rF rC Gin z).Ep
      (actualCorrectedSymWickRawExplicitJan02 hs s X' F' Ustar' cutF cutC η K a rX' rF' rC' Gin' w).Ep:=
  ActualOldColorPathLiftIso432.particle ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
    (actualCorrectedSymKTBetweenIsoJan02 hs s X X' F F' Ustar Ustar' cutF cutC η K a rX rX' rF rF' rC rC' Gin Gin' uG z w) z w

def actualCorrectedSymHoleBetweenIsoJan02(z w:ℂ):
    ActualOldColorPathLiftIso432
      (actualCorrectedSymWickRawExplicitJan02 hs s X F Ustar cutF cutC η K a rX rF rC Gin z).Eh
      (actualCorrectedSymWickRawExplicitJan02 hs s X' F' Ustar' cutF cutC η K a rX' rF' rC' Gin' w).Eh:=
  let uS:ActualOldColorPathLiftIso432 S0 S1:=⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
  let uP:=actualOldHistorySymmetricProjectionIso432 hs F F' cutF η K a rF rF' 1
  let uB:ActualOldColorPathLiftIso432 B0 B1:=(ActualOldColorPathLiftIso432.refl _).add (uG.stationaryC uP)
  let uH:=actualOldHistorySymmetricProjectionIso432 (hs++[s]) Ustar Ustar' cutC η K a rC rC' s.L
  ActualOldColorPathLiftIso432.hole uS uB uH
    (actualCorrectedSymKTBetweenIsoJan02 hs s X X' F F' Ustar Ustar' cutF cutC η K a rX rX' rF rF' rC rC' Gin Gin' uG z w) z w

variable (Vs:Paper.GaugeField N)(rVs:(Paper.Lattice N×Fin 4)→List Read)
def actualCorrectedSymSharpWickExplicitJan02(z:ℂ):ActualPhysicalWickPrimitiveBank N M Read:=
  let raw:=actualCorrectedSymWickRawExplicitJan02 hs s X F Ustar cutF cutC η K a rX rF rC Gin z
  let flat:=actualCorrectedSymWickRawExplicitJan02 hs s (fun _=>1) (fun _=>1) (fun _=>1)
    cutF cutC η K a rX rF rC (Gin.scale 0) 0
  let epIso:=actualCorrectedSymParticleBetweenIsoJan02 hs s X (fun _=>1) F (fun _=>1) Ustar (fun _=>1)
    cutF cutC η K a rX rX rF rF rC rC Gin (Gin.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z 0
  let ehIso:=actualCorrectedSymHoleBetweenIsoJan02 hs s X (fun _=>1) F (fun _=>1) Ustar (fun _=>1)
    cutF cutC η K a rX rX rF rF rC rC Gin (Gin.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z 0
  let ep:=actualGroupedEndDifference raw.Ep flat.Ep epIso.shape
    (fun i=>actualSmoothRoot s.L i.1) X rX a
  let eh:=actualGroupedEndDifference raw.Eh flat.Eh ehIso.shape Prod.fst X rX a
  let P1:=actualOldHistorySymCurrentP1432 hs Vs cutF η K a rVs
  {raw with P:=P1,Pc:=ActualCountableColorPath.one.add (P1.scale (-1)),
    Ep:=(actualOldHistoryFreeParticleEndBank432 hs s X cutF rX a).add ep,
    Eh:=(actualOldHistoryFreeHoleEndBank432 hs s X cutF rX a).add eh}

def actualCorrectedSymGraphRawExplicitJan02
    (Gout:ActualCountableColorPath (SpinSite M) (SpinSite M) Read)(z:ℂ):=
  actualColorOutputGraph S0 H0 (actualColorStationaryC Gout H0)
    (actualCorrectedSymKTExplicitJan02 hs s X F Ustar cutF cutC η K a rX rF rC Gin z) z

def actualCorrectedSymGraphExplicitJan02
    (Gout:ActualCountableColorPath (SpinSite M) (SpinSite M) Read)(z:ℂ):=
  let raw:=actualCorrectedSymGraphRawExplicitJan02 hs s X F Ustar cutF cutC η K a rX rF rC Gin Gout z
  let flat:=actualCorrectedSymGraphRawExplicitJan02 hs s (fun _=>1) (fun _=>1) (fun _=>1)
    cutF cutC η K a rX rF rC (Gin.scale 0) (Gout.scale 0) 0
  let uS:ActualOldColorPathLiftIso432 S0 (actualOldHistoryCurrentS432 s (fun _=>1) cutF a rX):=
    ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
  let uH:=actualOldHistorySymmetricProjectionIso432 (hs++[s]) Ustar (fun _=>1) cutC η K a rC rC s.L
  let uC:=ActualOldColorPathLiftIso432.stationaryC
    (G:=Gout) (G':=Gout.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ uH
  let uKT:=actualCorrectedSymKTBetweenIsoJan02 hs s X (fun _=>1) F (fun _=>1) Ustar (fun _=>1)
    cutF cutC η K a rX rX rF rF rC rC Gin (Gin.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z 0
  let u:=ActualOldColorPathLiftIso432.graph uS uH uC uKT z 0
  actualColorGroupedOutputGraph raw flat u.shape s.L Ustar rC a

def actualCorrectedSymContourExplicitJan02(z:ℂ):ActualRootContourPathFamily (SpinCompression N M) Read where
  bank ζ:=actualCorrectedSymCompressionResolventExplicitIsoJan02 hs s X F Ustar cutF cutC η K a rX rF rC Gin z ζ
  sameShape ζ:=(actualCorrectedSymCompressionResolventBetweenIsoJan02 hs s X X F F Ustar Ustar
    cutF cutC η K a rX rX rF rF rC rC Gin Gin (ActualOldColorPathLiftIso432.refl Gin) z z 0 ζ).shape

end Step17Source.Occupied.Marked
