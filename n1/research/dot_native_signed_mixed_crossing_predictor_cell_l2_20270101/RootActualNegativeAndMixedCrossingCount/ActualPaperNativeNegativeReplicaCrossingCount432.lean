import ActualPaperNativeMonotoneReplicaCrossingCount432
import ActualOldNativeCenteredForestCoordinateCore432

/-! Negative monotone fine path uses the actual stored predecessor.
Its k-th lower read is the reverse of the positive segment starting
at the actual negative endpoint. The count is identical to the
positive-axis book, not inferred from coarse endpoint inequality
(which would fail at M=1). -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualReplicaStraight851
 XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualReplicaParent851
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]

def actualPaperNegativeAxisEnd432(x:Site n)(j:Fin 4)(a:ℕ):Site n:=
  endSigned x (List.replicate a (.inr j))

theorem actualPaperNegativeAxisLowerReverse432
    (x:Site n)(j:Fin 4)(a k:ℕ)(hk:k<a):
    retreat (actualPaperNegativeAxisEnd432 x j k) j=
      straightEnd (actualPaperNegativeAxisEnd432 x j a) j (a-1-k):=by
  apply siteCoordInjective
  intro i
  change actualOldNativeCoord432 (retreat (actualPaperNegativeAxisEnd432 x j k) j) i=
    actualOldNativeCoord432 (straightEnd (actualPaperNegativeAxisEnd432 x j a) j (a-1-k)) i
  unfold actualPaperNegativeAxisEnd432 straightEnd
  rw [actualOldNativeCoordRetreat432,actualOldNativeCoordEndSigned432,
    actualOldNativeCoordEndSigned432,actualOldNativeCoordEndSigned432]
  by_cases h:j=i
  · subst i
    have hn:(a-1-k)+k+1=a:=by omega
    have hc:((a-1-k:ℕ):ZMod n)+(k:ZMod n)+1=(a:ZMod n):=by
      simpa [Nat.cast_add] using congrArg (fun q:ℕ=>(q:ZMod n)) hn
    simp [signedNet,stepCount_replicate]
    rw [←hc]
    ring
  · simp [signedNet,stepCount_replicate,h]

def actualPaperNegativeAxisCrossings432(L:ℕ)(x:Site n)(j:Fin 4)(a:ℕ):Finset ℕ:=by
  classical
  exact (Finset.range a).filter (fun k=>crosses L (retreat (actualPaperNegativeAxisEnd432 x j k) j) j)

theorem actualPaperNegativeAxisCrossingCount432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(x:Site n)(j:Fin 4)(a:ℕ):
    (actualPaperNegativeAxisCrossings432 L x j a).card≤a/L+1:=by
  classical
  let S:=actualPaperNegativeAxisCrossings432 L x j a
  let T:=actualPaperPositiveAxisCrossings432 L (actualPaperNegativeAxisEnd432 x j a) j a
  have hf:Set.MapsTo (fun k:ℕ=>a-1-k) (S:Set ℕ) (T:Set ℕ):=by
    intro k hk
    have he:k∈S:=hk
    obtain ⟨hr,hcross⟩:=Finset.mem_filter.mp he
    have hk':k<a:=Finset.mem_range.mp hr
    have ht:a-1-k<a:=by omega
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr ht,?_⟩
    rw [←actualPaperNegativeAxisLowerReverse432 x j a k hk']
    exact hcross
  have hi:(S:Set ℕ).InjOn (fun k:ℕ=>a-1-k):=by
    intro k hk l hl he
    have hk':k<a:=Finset.mem_range.mp (Finset.mem_filter.mp (show k∈S from hk)).1
    have hl':l<a:=Finset.mem_range.mp (Finset.mem_filter.mp (show l∈S from hl)).1
    change a-1-k=a-1-l at he
    omega
  exact (Finset.card_le_card_of_injOn (fun k:ℕ=>a-1-k) hf hi).trans
    (actualPaperPositiveAxisCrossingCount432 L hL hn _ j a)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPaperNegativeAxisLowerReverse432
#print axioms Step17Source.Occupied.Marked.actualPaperNegativeAxisCrossingCount432
