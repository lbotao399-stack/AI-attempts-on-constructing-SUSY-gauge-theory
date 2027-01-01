import ActualOldNativeAffineSignedReplicaCrossing432
import OriginalActualReplicaPlaquetteRebound851
/-! Exact same old actual AffineChannel signed field commutes with
literal centeredReplica at odd L. Negative stored link uses the
actual signed predecessor and inverse parent link; use crossing
predicate and not inequality of periodic coarse endpoints. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851
 XuGap.ActualNativeSignedRootedPredictor851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]

theorem actualOldNativeAffineSignedReplicaCommute432(L:ℕ)(hL:0<L)(hOdd:L%2=1)(hn:n=L*m)
    (h:ActualOldNativeAffineChannel432)(V:Config m):
    actualOldNativeAffineSignedField432 (centeredReplica (n:=n) L V) h=
      centeredReplica L (actualOldNativeAffineSignedField432 V h):=by
  funext e
  rcases e with ⟨x,i⟩
  by_cases hi:h.2 i=true
  · unfold actualOldNativeAffineSignedField432 actualOldNativeAffineSignedStored432
    simp only [hi,if_true,centeredReplica]
    have heq:=actualOldNativeAffineReplicaCrossPos432 L hL hOdd hn h x i hi
    by_cases hc:crosses L x i
    · have hc':crosses L (actualOldNativeAffineSignedSite432 h x) (h.1 i):=heq.mpr hc
      simp only [hc,hc',if_true]
      rw [actualOldNativeAffineSignedCenteredParent432 L hOdd hL hn h x]
    · have hc':¬crosses L (actualOldNativeAffineSignedSite432 h x) (h.1 i):=fun hh=>hc (heq.mp hh)
      simp [hc,hc']
  · have hf:h.2 i=false:=Bool.eq_false_iff.mpr hi
    unfold actualOldNativeAffineSignedField432 actualOldNativeAffineSignedStored432
    simp only [hf,Bool.false_eq_true,if_false,centeredReplica]
    have heq:=actualOldNativeAffineReplicaCrossNeg432 L hL hOdd hn h x i hf
    by_cases hc:crosses L x i
    · have hc':crosses L (retreat (actualOldNativeAffineSignedSite432 h x) (h.1 i)) (h.1 i):=heq.mpr hc
      simp only [hc,hc',if_true]
      have he:actualOldNativeAffineSignedSite432 h (advance x i)=
          retreat (actualOldNativeAffineSignedSite432 h x) (h.1 i):=by
        simpa [hf] using actualOldNativeAffineSignedSiteAdvance432 h x i
      have hec:actualOldNativeAffineSignedSite432 h (advance (physicalParent (m:=m) L x) i)=
          retreat (actualOldNativeAffineSignedSite432 h (physicalParent (m:=m) L x)) (h.1 i):=by
        simpa [hf] using actualOldNativeAffineSignedSiteAdvance432 h (physicalParent (m:=m) L x) i
      rw [←he,actualOldNativeAffineSignedCenteredParent432 L hOdd hL hn h (advance x i),
        physicalParentAdvance L hn x i,if_pos hc,hec]
    · have hc':¬crosses L (retreat (actualOldNativeAffineSignedSite432 h x) (h.1 i)) (h.1 i):=fun hh=>hc (heq.mp hh)
      simp [hc,hc']

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineSignedReplicaCommute432
