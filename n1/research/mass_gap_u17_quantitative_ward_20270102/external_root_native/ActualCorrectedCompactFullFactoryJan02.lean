import ActualCorrectedScalarTransportLeafPriceJan02
import ActualCorrectedExplicitGraphEnvelopeBoundJan02

/-! Literal universal per-label compact factory: actual S/A/free
scalars, original P/H signed label envelope, actual projected
prior Gin, actual grouped E and raw/flat Ep/Eh.
This removes arbitrary single-label price bounds; not the
protected small weighted Neumann/row bound. Native replay pending. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
variable {N M:ℕ+}{Read:Type}

def actualHistoryProjectionCompactBlockPriceJan02
    (hs:List ActualSmoothOccupiedStep)(U:Paper.GaugeField N)
    (cut:Paper.Lattice N)(η K:ℝ)(r:(Paper.Lattice N×Fin 4)→List Read)
    (stride:ℕ)(a:ℝ)(hη:0<η)(hK:0<K):
    ActualColorLabelMajorantJan02 (actualOldHistorySymmetricProjectionBank432 hs U cut η K r stride a) :=
  actualColorEnvelopeEntryMajorantJan02 _
    (actualHistoryProjectionEntryEnvelopeJan02 hs U cut η K r stride a)
    (actualHistoryProjectionEnvelopeIsoJan02 hs U cut η K r stride a).shape
    (actualHistoryProjectionEntryDomJan02 hs U cut η K r stride a hη hK)

def actualExplicitIncomingCompactBlockPriceJan02
    (prior:ExplicitGraphState N)(s:ActualSmoothOccupiedStep)(U:Paper.GaugeField N)
    (cut:Paper.Lattice N)(r:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ):
    ActualColorLabelMajorantJan02 (explicitIncomingBank prior s U cut r a) :=
  actualColorEnvelopeEntryMajorantJan02 _
    (explicitIncomingGraphEntryEnvelopeJan02 prior s U cut r a)
    (actualExplicitIncomingEnvelopeIsoJan02 prior s U r cut a).shape
    (actualExplicitIncomingEnvelopeDomJan02 prior s U r cut a)

variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (X F Vs:Paper.GaugeField N)(U:Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rX rF rVs:(Paper.Lattice N×Fin 4)→List Read)
variable (rC:(Paper.Lattice M×Fin 4)→List Read)
variable (prior:ExplicitGraphState N)
local notation "Gin"=>explicitIncomingBank prior s F cutF rF a
local notation "S"=>actualOldHistoryCurrentS432 s X cutF a rX
local notation "A"=>actualOldHistoryCellCorrectorBank432 (M:=M) hs s 0 X cutF rX a
local notation "E" z=>actualCorrectedSymCompressionResidualExplicitIsoJan02
  hs s X F U cutF cutC η K a rX rF rC Gin z 0
local notation "Pf"=>actualOldHistorySymCurrentP0432 hs F cutF η K a rF
local notation "Pv"=>actualOldHistorySymCurrentP1432 hs Vs cutF η K a rVs
local notation "H"=>actualOldHistorySymCurrentH432 hs s U cutC η K a rC
local notation "R" z=>actualCorrectedSymWickRawExplicitJan02 hs s X F U cutF cutC η K a rX rF rC Gin z
local notation "Rflat"=>actualCorrectedSymWickRawExplicitJan02 hs s (fun _=>1) (fun _=>1) (fun _=>1)
  cutF cutC η K a rX rF rC (Gin.scale 0) 0
local notation "uEp" z=>actualCorrectedSymParticleBetweenIsoJan02 hs s X (fun _=>1) F (fun _=>1) U (fun _=>1)
  cutF cutC η K a rX rX rF rF rC rC Gin (Gin.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z 0
local notation "uEh" z=>actualCorrectedSymHoleBetweenIsoJan02 hs s X (fun _=>1) F (fun _=>1) U (fun _=>1)
  cutF cutC η K a rX rX rF rF rC rC Gin (Gin.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z 0
local notation "ep" z=>actualGroupedEndDifference (R z).Ep Rflat.Ep (uEp z).shape
  (fun i=>actualSmoothRoot s.L i.1) X rX a
local notation "eh" z=>actualGroupedEndDifference (R z).Eh Rflat.Eh (uEh z).shape Prod.fst X rX a

structure ActualCorrectedCompactLeavesJan02 (z:ℂ) where
  Sprice:ActualColorLabelMajorantJan02 S
  Aprice:ActualColorLabelMajorantJan02 A
  Eprice:ActualColorLabelMajorantJan02 (E z)
  P0price:ActualColorLabelMajorantJan02 Pf
  P1price:ActualColorLabelMajorantJan02 Pv
  Hprice:ActualColorLabelMajorantJan02 H
  Ginprice:ActualColorLabelMajorantJan02 Gin
  freeEp:ActualColorLabelMajorantJan02 (actualOldHistoryFreeParticleEndBank432 hs s X cutF rX a)
  freeEh:ActualColorLabelMajorantJan02 (actualOldHistoryFreeHoleEndBank432 hs s X cutF rX a)
  EpDiff:ActualColorLabelMajorantJan02 (ep z)
  EhDiff:ActualColorLabelMajorantJan02 (eh z)

def actualCorrectedCompactLeavesJan02 (z:ℂ)(hη:0<η)(hK:0<K):
    ActualCorrectedCompactLeavesJan02 hs s X F Vs U cutF cutC η K a rX rF rVs rC prior z := by
  let s0:=actualSmoothColumnCompactPriceJan02 (M:=M) s X cutF rX a
  let a0:=actualCorrectorCompactPriceJan02 (M:=M) hs s X cutF rX a 0
  let p0:=actualHistoryProjectionCompactBlockPriceJan02 hs F cutF η K rF 1 a hη hK
  let p1:=actualHistoryProjectionCompactBlockPriceJan02 hs Vs cutF η K rVs 1 a hη hK
  let h0:=actualHistoryProjectionCompactBlockPriceJan02 (hs++[s]) U cutC η K rC s.L a hη hK
  let g0:=actualExplicitIncomingCompactBlockPriceJan02 prior s F cutF rF a
  let sf:=actualSmoothColumnCompactPriceJan02 (N:=N)(M:=M) s (fun _=>1) cutF rX a
  let af:=actualCorrectorCompactPriceJan02 (N:=N)(M:=M) hs s (fun _=>1) cutF rX a 0
  let pf:=actualHistoryProjectionCompactBlockPriceJan02 hs (fun _=>1) cutF η K rF 1 a hη hK
  let hf:=actualHistoryProjectionCompactBlockPriceJan02 (hs++[s]) (fun _=>1) cutC η K rC s.L a hη hK
  let e0:=actualCorrectedSymCompactResidualPriceJan02 hs s X F U cutF cutC η K a rX rF rC Gin
    z s0 p0 h0 g0 a0 sf pf hf af
    (fun _ _ _=>le_of_eq (actualPaperAdjointOpNormJan02 _))
  let ef:=actualCorrectedSymCompactResidualPriceJan02 hs s (fun _=>1) (fun _=>1) (fun _=>1)
    cutF cutC η K a rX rF rC (Gin.scale 0) 0 sf pf hf (g0.scale 0) af sf pf hf af
    (fun _ _ _=>le_of_eq (actualPaperAdjointOpNormJan02 _))
  let q0:=actualCorrectedSymCompactRawWickPriceJan02 hs s X F U cutF cutC η K a rX rF rC Gin
    z s0 p0 h0 g0 a0 e0
  let qf:=actualCorrectedSymCompactRawWickPriceJan02 hs s (fun _=>1) (fun _=>1) (fun _=>1)
    cutF cutC η K a rX rF rC (Gin.scale 0) 0 sf pf hf (g0.scale 0) af ef
  exact ⟨s0,a0,e0,p0,p1,h0,g0,
    actualFreeParticleCompactPriceJan02 hs s X cutF rX a,
    actualFreeHoleCompactPriceJan02 hs s X cutF rX a,
    actualGroupedEndUniversalMajorantJan02 (R z).Ep Rflat.Ep (uEp z).shape
      (fun i=>actualSmoothRoot s.L i.1) X rX a q0.Ep qf.Ep
      (fun _ _ _=>le_of_eq (actualPaperAdjointOpNormJan02 _)),
    actualGroupedEndUniversalMajorantJan02 (R z).Eh Rflat.Eh (uEh z).shape
      Prod.fst X rX a q0.Eh qf.Eh (fun _ _ _=>le_of_eq (actualPaperAdjointOpNormJan02 _))⟩

end
end Step17Source.Occupied.Marked
