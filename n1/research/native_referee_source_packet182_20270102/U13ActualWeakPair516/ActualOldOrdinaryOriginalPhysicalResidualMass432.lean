import ActualOldOrdinaryOriginalPhysicalRateRebind432
import ActualOldOrdinaryOriginalRatePairMass432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators ENNReal
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {N M:ℕ}[NeZero N][NeZero M]{Read:Type}

theorem actualOldOrdinaryOriginalPhysicalResidualMass432
    (s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep)(hNM:N=s.L*M)
    (Vf:((Fin 4→ZMod N)×Fin 4)→SU2)(U:Config N)(Ustar:((Fin 4→ZMod M)×Fin 4)→SU2)
    (cutF:Fin 4→ZMod N)(cutC:Fin 4→ZMod M)(η K:ℝ)
    (readF readColumn:((Fin 4→ZMod N)×Fin 4)→List Read)(readC:((Fin 4→ZMod M)×Fin 4)→List Read)
    (Gin:ℝ→ActualOldOrdinaryOriginalFineBank432 N Read)
    (rGin:∀a,0≤a→ActualOldOrdinaryOriginalPathReserve432 a (Gin a) (Gin (2*a)))
    (hGin:∀a,actualOldOrdinaryPathEndpointSupport432 (Gin a) Prod.fst Prod.fst)(z ζ:ℂ)(a:ℝ):
    let C:=actualOldOrdinaryOriginalPhysicalCompressionRatePair432 s tail hNM Vf (actualOldOrdinaryOriginalTupleField432 U) Ustar cutF cutC η K readF readColumn readC Gin rGin hGin z ζ
    let F:=actualOldOrdinaryOriginalCompressionPairedProduct432 s tail Vf (actualOldOrdinaryOriginalTupleField432 U) Ustar cutF cutC η K a readF readColumn readC (Gin a) z ζ
    ∀b:ℝ≥0∞, actualOldOrdinaryPathMassCap432 (C.grouped U readColumn a) b →
      actualOldOrdinaryPathMassCap432 (actualOldOrdinaryOriginalCompressionResidual432 F s.L (actualOldOrdinaryOriginalTupleField432 U) readColumn a) b := by
  intro C F b hb
  have hEq:=actualOldOrdinaryOriginalPhysicalRatePairedEq432 s tail hNM Vf (actualOldOrdinaryOriginalTupleField432 U) Ustar cutF cutC η K readF readColumn readC Gin rGin hGin z ζ a
  change (⟨C.raw a,C.flat a,(C.shape a).equiv,(C.shape a).lift_eq⟩ : ActualOldOrdinaryOriginalCompressionPaired432 (ActualOldOrdinaryOriginalCompression432 N M) Read)=F at hEq
  rw [←hEq]
  change actualOldOrdinaryPathMassCap432 ((C.grouped U readColumn a).scale (-1)) b
  constructor
  · intro i c
    rw [ActualCountableColorPath.positiveRowMass_scale]
    simpa using hb.1 i c
  · intro j e
    rw [ActualCountableColorPath.positiveColumnMass_scale]
    simpa using hb.2 j e
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalPhysicalResidualMass432
