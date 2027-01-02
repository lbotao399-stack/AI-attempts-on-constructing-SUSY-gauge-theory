import ActualIntrinsicCanonicalRegionPriceReentryJan02
import ActualCorrectedHistoryCompactPriceReplayJan02
import ActualCorrectedGraphCompactPriceReplayJan02
import ActualExplicitFiniteColorPricePullJan02

/-! Literal compact original sign/graph per-label envelopes
on the actual selected physical hybrid fields. No independent
wordCap nor arbitrary primitive bound. This is the finite
actual source envelope: small summed weighted budgets and
continuum passage require separate sharp estimates. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
variable {N:ℕ+}{Read:Type}
variable (hs:List ActualSmoothOccupiedStep)(U V:Paper.GaugeField N)
variable (cut:Paper.Lattice N)(η K a:ℝ)
variable (rU rV:(Paper.Lattice N×Fin 4)→List Read)(stride:ℕ)

def actualIntrinsicRegionHalfSignCompactPriceJan02(hη:0<η)(hK:0<K):
    ActualColorLabelMajorantJan02
      (actualOldHistorySymLiteralCumulativeSignPart432 hs U cut η K rU stride a):=
  actualColorEnvelopeEntryMajorantJan02 _
    (actualHistoryRegionSignEntryEnvelopeJan02 hs U cut η K rU stride a)
    (actualHistoryRegionSignEnvelopeIsoJan02 hs U cut η K rU stride a).shape
    (actualHistoryRegionSignEntryDomJan02 hs U cut η K rU stride a hη hK)

theorem actualIntrinsicRegionHalfSignEnvelopeReplayJan02:
    ActualEnvelopeReplayJan02
      (actualOldHistorySymLiteralCumulativeSignIso432 hs U V cut η K a rU rV stride)
      (actualHistoryRegionSignEnvelopeIsoJan02 hs U cut η K rU stride a)
      (actualHistoryRegionSignEnvelopeIsoJan02 hs V cut η K rV stride a):=
  ActualEnvelopeReplayJan02.scale _ _ _
    (actualHistorySymmetricEnvelopeReplayJan02 hs U V cut η K a rU rV stride) _ _ _

theorem actualIntrinsicRegionHalfSignCompactPriceReplayJan02(hη:0<η)(hK:0<K):
    ActualColorLabelMajorantJan02.PriceAgree
      (actualOldHistorySymLiteralCumulativeSignIso432 hs U V cut η K a rU rV stride)
      (actualIntrinsicRegionHalfSignCompactPriceJan02 hs U cut η K a rU stride hη hK)
      (actualIntrinsicRegionHalfSignCompactPriceJan02 hs V cut η K a rV stride hη hK):=
  actualEnvelopeBlockPriceReplayJan02 _ _ _
    (actualIntrinsicRegionHalfSignEnvelopeReplayJan02 hs U V cut η K a rU rV stride)
    (actualHistoryRegionSignEntryDomJan02 hs U cut η K rU stride a hη hK)
    (actualHistoryRegionSignEntryDomJan02 hs V cut η K rV stride a hη hK)

end
end Step17Source.Occupied.Marked

namespace Step17Source.Occupied.ExplicitCorrectedFixedSymmetricRegionJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open XuGap.ActualFiniteSU2OverlapU01
open OriginalActualCompletePathMatrix948
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
variable {N M:ℕ+}{Read Key I Chart:Type}{q:ℕ}
 [Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "FS"=>Slot N.val
variable [LinearOrder FS]
variable (T:ActualOldOrdinaryStationaryPhysicalTemplate N M Read Key I)
variable (prior:ExplicitGraphState N)
local notation "C"=>T.common
variable (Fmaster Vmaster:Paper.GaugeField N)
variable (regionOf:ActualMidStoredLink432 N→Option (Fin q))
variable (readF readVs query:(Paper.Lattice N×Fin 4)→List Read)(j:Fin q)
variable (d:ActualExplicitMasterRegionSelectionsJan02 T prior Fmaster Vmaster regionOf readF readVs query j)
variable (Fc Vsc:Chart→Paper.GaugeField N)
variable (hη:0<C.η)(hK:0<C.K)
local notation "FX"=>fun t:Option Chart=>t.elim Fmaster Fc
local notation "VX"=>fun t:Option Chart=>t.elim Vmaster Vsc
local notation "U" z k=>actualHybridMidField432 (FX z) (VX z) regionOf k
local notation "r" stage=>actualOldHybridSignReadMap432 readF readVs query regionOf stage
local notation "f"=>actualCenteredFineCut N C.spinStep.L C.cutF
local notation "k"=>j.val+1
local notation "slot"=>actualOldCenteredFineSlotEquiv432 N C.spinStep.L C.cutF
local notation "SIGN" z stage=>actualOldHistorySymLiteralCumulativeHybridSignBank432 C.spinHs C.spinStep C.cutF
    (FX z) (VX z) regionOf stage readF readVs query C.η C.K C.a
local notation "GRAPH" z stage=>explicitHybridGraph T prior FX VX regionOf readF readVs query z stage
local notation "SP" z stage=>actualIntrinsicRegionHalfSignCompactPriceJan02 C.spinHs
  (U z stage) f C.η C.K C.a (r stage) 1 hη hK
local notation "GP" z stage=>actualColorStationaryCMajorantJan02
  (explicitIncomingBank prior C.spinStep (U z stage) f (r stage) C.a)
  (actualOldHistorySymmetricProjectionBank432 C.spinHs (U z stage) f C.η C.K (r stage) 1 C.a)
  (actualExplicitIncomingCompactBlockPriceJan02 prior C.spinStep (U z stage) f (r stage) C.a)
  (actualHistoryProjectionCompactBlockPriceJan02 C.spinHs (U z stage) f C.η C.K (r stage) 1 C.a hη hK)
local notation "SIso" z w stage older=>actualOldHistorySymLiteralCumulativeSignIso432 C.spinHs
  (U z stage) (U w older) f C.η C.K C.a (r stage) (r older) 1
local notation "GIso" z w stage older=>explicitHybridGraphIso T prior FX VX regionOf readF readVs query
  z w stage older
local notation "S0M"=>fixedNewestSign T FX VX none regionOf readF readVs query j d.sKeep none
local notation "G0M"=>fixedNewestGraph T prior FX VX none regionOf readF readVs query j d.gKeep none
local notation "S1" z=>fixedNewestSign T FX VX none regionOf readF readVs query j d.sKeep (some z)
local notation "S0" z=>fixedOlderSign T FX VX none regionOf readF readVs query j d.sKeep (some z)
local notation "G1" z=>fixedNewestGraph T prior FX VX none regionOf readF readVs query j d.gKeep (some z)
local notation "G0" z=>fixedOlderGraph T prior FX VX none regionOf readF readVs query j d.gKeep (some z)

/-- Exact positive compact price independent of which actual
hybrid field or old/new read list is selected at this stage.
The underlying physical coefficients DO change. -/
theorem actualIntrinsicRegionSignPriceReplayJan02(z w:Option Chart)(stage older:ℕ):
    ActualColorLabelMajorantJan02.PriceAgree (SIso z w stage older) (SP z stage) (SP w older):=
  actualIntrinsicRegionHalfSignCompactPriceReplayJan02 C.spinHs
    (U z stage) (U w older) f C.η C.K C.a (r stage) (r older) 1 hη hK

theorem actualIntrinsicRegionGraphPriceReplayJan02(z w:Option Chart)(stage older:ℕ):
    ActualColorLabelMajorantJan02.PriceAgree (GIso z w stage older) (GP z stage) (GP w older):=by
  unfold explicitHybridGraphIso
  have h:=actualExplicitIncomingCompactPriceReplayJan02 prior C.spinStep
    (U z stage) (U w older) f (r stage) (r older) C.a
  have hu:explicitIncomingIso T prior (U z stage) (U w older) (r stage) (r older)=
      explicitIncomingLiftIso prior C.spinStep (U z stage) (U w older) f (r stage) (r older) C.a:=by
    cases prior <;> rfl
  rw [hu]
  exact ActualColorLabelMajorantJan02.priceAgree_stationaryC _ _
    (actualHistoryProjectionCompactPriceReplayJan02 C.spinHs (U z stage) (U w older)
      f C.η C.K C.a (r stage) (r older) 1 hη hK) h

local notation "sPrice" i l p=>(SP none k).price (slot i).1 (slot l).1 p.val
local notation "gPrice" i l p=>(GP none k).price (slot i).1 (slot l).1 p.val

/-- Exact chart anchor is self-map inverse then physical
shape. Price agreement on the literal self-map makes its
inverse harmless. The same master latest path supplies the
old path's positive price via the actual oldest rebind. -/
theorem actualIntrinsicRegionSignAnchorPriceJan02(z:Chart)(i l:SpinSite N)
    (p:(SIGN none k).Path i l):
    (SP (some z) k).price i l
      ((((SIso none none k k).shape i l).symm.trans ((SIso none (some z) k k).shape i l)) p)=
      (SP none k).price i l p:=by
  let u:=((SIso none none k k).shape i l).symm p
  have h0:=actualIntrinsicRegionSignPriceReplayJan02 T Fmaster Vmaster regionOf readF readVs query
    Fc Vsc hη hK none none k k i l u
  have hz:=actualIntrinsicRegionSignPriceReplayJan02 T Fmaster Vmaster regionOf readF readVs query
    Fc Vsc hη hK none (some z) k k i l u
  simpa [u,Equiv.trans_apply] using hz.symm.trans h0

theorem actualIntrinsicRegionGraphAnchorPriceJan02(z:Chart)(i l:SpinSite N)
    (p:(GRAPH none k).Path i l):
    (GP (some z) k).price i l
      ((((GIso none none k k).shape i l).symm.trans ((GIso none (some z) k k).shape i l)) p)=
      (GP none k).price i l p:=by
  let u:=((GIso none none k k).shape i l).symm p
  have h0:=actualIntrinsicRegionGraphPriceReplayJan02 T prior Fmaster Vmaster regionOf readF readVs query
    Fc Vsc hη hK none none k k i l u
  have hz:=actualIntrinsicRegionGraphPriceReplayJan02 T prior Fmaster Vmaster regionOf readF readVs query
    Fc Vsc hη hK none (some z) k k i l u
  simpa [u,Equiv.trans_apply] using hz.symm.trans h0

/-- Direct four physical primitive prices from universal
actual fixed sign and explicit stationary graph positive
compact envelopes. The selected finite kept labels are
never replaced with a signed matrix norm. -/
def actualIntrinsicRegionCompactPrimitiveReceiptJan02:
    ActualIntrinsicCanonicalRegionPrimitiveReceiptJan02 T prior Fmaster Vmaster
      regionOf readF readVs query j d Fc Vsc where
  prices:={
    signNew:=fun i l p=>sPrice i l p
    signOld:=fun i l p=>sPrice i l p
    graphNew:=fun i l p=>gPrice i l p
    graphOld:=fun i l p=>gPrice i l p}
  signNew z i l p:=by
    let a:=(slot i).1
    let b:=(slot l).1
    let v:=(((SIso none none k k).shape a b).symm.trans ((SIso none (some z) k k).shape a b)) p.val
    change ‖(SIGN (some z) k).coeff a b v (slot i).2 (slot l).2‖≤sPrice i l p
    exact ((actualExplicitColorBlockEntryNormJan02 _ _ _).trans ((SP (some z) k).bound a b v)).trans_eq
      (actualIntrinsicRegionSignAnchorPriceJan02 T Fmaster Vmaster regionOf readF readVs query j
        Fc Vsc hη hK z a b p.val)
  signOld z i l p:=by
    let a:=(slot i).1
    let b:=(slot l).1
    let v:=(((SIso none none k k).shape a b).symm.trans ((SIso none (some z) k k).shape a b)) p.val
    let w:=(SIso (some z) (some z) k j.val).shape a b v
    change ‖(SIGN (some z) j.val).coeff a b w (slot i).2 (slot l).2‖≤sPrice i l p
    have h:=actualIntrinsicRegionSignPriceReplayJan02 T Fmaster Vmaster regionOf readF readVs query
      Fc Vsc hη hK (some z) (some z) k j.val a b v
    exact ((actualExplicitColorBlockEntryNormJan02 _ _ _).trans ((SP (some z) j.val).bound a b w)).trans_eq
      (h.symm.trans (actualIntrinsicRegionSignAnchorPriceJan02 T Fmaster Vmaster regionOf readF readVs query
        j Fc Vsc hη hK z a b p.val))
  graphNew z i l p:=by
    let a:=(slot i).1
    let b:=(slot l).1
    let v:=(((GIso none none k k).shape a b).symm.trans ((GIso none (some z) k k).shape a b)) p.val
    change ‖(GRAPH (some z) k).coeff a b v (slot i).2 (slot l).2‖≤gPrice i l p
    exact ((actualExplicitColorBlockEntryNormJan02 _ _ _).trans ((GP (some z) k).bound a b v)).trans_eq
      (actualIntrinsicRegionGraphAnchorPriceJan02 T prior Fmaster Vmaster regionOf readF readVs query j
        Fc Vsc hη hK z a b p.val)
  graphOld z i l p:=by
    let a:=(slot i).1
    let b:=(slot l).1
    let v:=(((GIso none none k k).shape a b).symm.trans ((GIso none (some z) k k).shape a b)) p.val
    let w:=(GIso (some z) (some z) k j.val).shape a b v
    change ‖(GRAPH (some z) j.val).coeff a b w (slot i).2 (slot l).2‖≤gPrice i l p
    have h:=actualIntrinsicRegionGraphPriceReplayJan02 T prior Fmaster Vmaster regionOf readF readVs query
      Fc Vsc hη hK (some z) (some z) k j.val a b v
    exact ((actualExplicitColorBlockEntryNormJan02 _ _ _).trans ((GP (some z) j.val).bound a b w)).trans_eq
      (h.symm.trans (actualIntrinsicRegionGraphAnchorPriceJan02 T prior Fmaster Vmaster regionOf readF readVs query
        j Fc Vsc hη hK z a b p.val))

end
end Step17Source.Occupied.ExplicitCorrectedFixedSymmetricRegionJan02
