import ActualOldOrdinaryOriginalCompressionRowEnvelope432
import ActualOldOrdinaryOriginalGroupedStationaryMass432
/-! Original chronological stationary Gin has zero flat coefficients
but retains exactly the same occurrence/reads/lift. The actual raw
mass at spare rates is the remaining prior source, not fabricated.
The corresponding original stationary B has small grouped mass. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators ENNReal
set_option maxHeartbeats 1300000
attribute [local instance] Classical.propDecidable
variable {N:ℕ}[NeZero N]{Read:Type}
open ActualOldOrdinaryOriginalRatePair432

theorem actualOldOrdinaryOriginalGinEnvelope432
    (Gin:ℝ→ActualOldOrdinaryOriginalFineBank432 N Read)
    (rGin:∀a,0≤a→ActualOldOrdinaryOriginalPathReserve432 a (Gin a) (Gin (2*a)))
    (hGin:∀a,actualOldOrdinaryPathEndpointSupport432 (Gin a) Prod.fst Prod.fst)
    (U:Config N)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ)(ha:0≤a)(g:ℝ≥0∞)
    (h0:actualOldOrdinaryPathMassCap432 (Gin a) g)
    (h2:actualOldOrdinaryPathMassCap432 (Gin (2*a)) g)
    (h4:actualOldOrdinaryPathMassCap432 (Gin (2*(2*a))) g):
    Envelope (actualOldOrdinaryOriginalGinRatePair432 Gin rGin hGin) U readF a g g:=by
  have hf(r:ℝ)(h:actualOldOrdinaryPathMassCap432 (Gin r) g):
      actualOldOrdinaryPathMassCap432 ((Gin r).scale 0) g:=by
    constructor
    · intro i c;rw [ActualCountableColorPath.positiveRowMass_scale];simp
    · intro j e;rw [ActualCountableColorPath.positiveColumnMass_scale];simp
  refine ⟨h0,h2,h4,hf a h0,hf (2*a) h2,hf (2*(2*a)) h4,?_,?_⟩
  · intro i c
    have hh:=actualOldOrdinaryOriginalGroupedZeroMassReserve432 N a (F:=(Gin a).scale 0) (rGin a ha) (fun _ _=>Equiv.refl _)
      (fun i j p=>by simp [ActualCountableColorPath.scale]) Prod.fst (actualOldOrdinaryOriginalTupleField432 U) readF i i c c
    exact hh.1.trans (h2.1 i c)
  · intro j e
    have hh:=actualOldOrdinaryOriginalGroupedZeroMassReserve432 N a (F:=(Gin a).scale 0) (rGin a ha) (fun _ _=>Equiv.refl _)
      (fun i j p=>by simp [ActualCountableColorPath.scale]) Prod.fst (actualOldOrdinaryOriginalTupleField432 U) readF j j e e
    exact hh.2.trans (h2.2 j e)

theorem actualOldOrdinaryOriginalStationaryEnvelope432
    (P:ActualOldOrdinaryOriginalPRatePair432 N Read)
    (Gin:ℝ→ActualOldOrdinaryOriginalFineBank432 N Read)
    (rGin:∀a,0≤a→ActualOldOrdinaryOriginalPathReserve432 a (Gin a) (Gin (2*a)))
    (hGin:∀a,actualOldOrdinaryPathEndpointSupport432 (Gin a) Prod.fst Prod.fst)
    (U:Config N)(readF:((Fin 4→ZMod N)×Fin 4)→List Read)(a:ℝ)(ha:0≤a)(g p e:ℝ≥0∞)
    (hP:Envelope P U readF a p e)
    (h0:actualOldOrdinaryPathMassCap432 (Gin a) g)
    (h2:actualOldOrdinaryPathMassCap432 (Gin (2*a)) g)
    (h4:actualOldOrdinaryPathMassCap432 (Gin (2*(2*a))) g):
    Envelope (actualOldOrdinaryOriginalStationaryRatePair432 P (actualOldOrdinaryOriginalGinRatePair432 Gin rGin hGin))
      U readF a (1+(1+p)*g*p) ((1+p)*g*p):=by
  let G:=actualOldOrdinaryOriginalGinRatePair432 Gin rGin hGin
  let B:=actualOldOrdinaryOriginalStationaryRatePair432 P G
  have hG:=actualOldOrdinaryOriginalGinEnvelope432 Gin rGin hGin U readF a ha g h0 h2 h4
  have hm(A A':ActualOldOrdinaryOriginalFineBank432 N Read)
      (hA:actualOldOrdinaryPathMassCap432 A g)(hA':actualOldOrdinaryPathMassCap432 A' p):
      actualOldOrdinaryPathMassCap432 (actualOldOrdinaryOriginalColorStationaryB432 A A') (1+(1+p)*g*p):=by
    constructor
    · intro i c;exact (actualOldOrdinaryOriginalStationaryMass432 A A' g p hA.1 hA.2 hA'.1 hA'.2 i c).2.2.1
    · intro j e;exact (actualOldOrdinaryOriginalStationaryMass432 A A' g p hA.1 hA.2 hA'.1 hA'.2 j e).2.2.2
  refine ⟨hm _ _ hG.raw0 hP.raw0,hm _ _ hG.raw2 hP.raw2,hm _ _ hG.raw4 hP.raw4,
    hm _ _ hG.flat0 hP.flat0,hm _ _ hG.flat2 hP.flat2,hm _ _ hG.flat4 hP.flat4,?_,?_⟩
  · intro i c
    exact (actualOldOrdinaryOriginalGroupedStationaryMass432 (Gin a) (Gin (2*a)) (P.raw a) (P.raw (2*a)) (P.flat a)
      (P.shape a) a ha (rGin a ha) (P.rawReserve a ha) Prod.fst (actualOldOrdinaryOriginalTupleField432 U) readF g p h2 hP.raw2 i c).1
  · intro j e
    exact (actualOldOrdinaryOriginalGroupedStationaryMass432 (Gin a) (Gin (2*a)) (P.raw a) (P.raw (2*a)) (P.flat a)
      (P.shape a) a ha (rGin a ha) (P.rawReserve a ha) Prod.fst (actualOldOrdinaryOriginalTupleField432 U) readF g p h2 hP.raw2 j e).2
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalGinEnvelope432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalStationaryEnvelope432
