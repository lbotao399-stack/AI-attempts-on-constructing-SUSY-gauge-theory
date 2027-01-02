import Step05ActualNativePinnedLiftRootSumCore432
import Step05ActualNativeCrossPeriodCovPolarEventually432

/-! Exact finite original pinned root sum uses the actual lifted
occurrence roster once for each root. For sufficiently large periods
all selected roots and every local physical polar coefficient agree. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators
variable {n:ℕ}[NeZero n]
theorem rawTopNativePinnedPhysicalPolarSumEventually432{k:ℕ}(q:Fin k→RawTopNativeLiftedJetSlot432)
    (s:Fin k)(p:List Step)(i j:Fin 4)(c:Fin 3):
    ∃P:ℕ,∀(n m:ℕ)[NeZero n][NeZero m],2*P<n→2*P<m→
      (∑x:Site n,rawTopNativePinnedPhysicalPolar432 q p i j c x)=
      ∑x:Site m,rawTopNativePinnedPhysicalPolar432 q p i j c x:=by
  classical
  let V:=rawTopNativeLiftedPinnedRoots432 (q s).1 p i j
  let D:=V.toList++(List.ofFn q).map (fun t=>t.1.1)++
    V.toList.flatMap (fun x=>(rawTopNativeLiftedCovDescriptors432 x p i j).map (fun d=>d.1.1))
  obtain ⟨P,hD⟩:=rawTopNativeLiftedCoordinateListBound432 D
  have hV:∀z∈V,∀a,|z a|≤(P:ℤ):=by
    intro z hz a
    exact hD z (by simp [D,hz]) a
  have hQ:∀t a,|(q t).1.1 a|≤(P:ℤ):=by
    intro t a
    apply hD (q t).1.1
    simp [D,List.mem_ofFn]
  have hPath:∀x∈V,∀d∈rawTopNativeLiftedCovDescriptors432 x p i j,∀a,|d.1.1 a|≤(P:ℤ):=by
    intro x hx d hd a
    apply hD d.1.1
    simp only [D,List.mem_append,List.mem_flatMap,List.mem_map,Finset.mem_toList]
    exact Or.inr ⟨x,hx,d,hd,rfl⟩
  refine ⟨P,?_⟩
  intro n m _ _ hn hm
  rw [rawTopNativePinnedPhysicalPolarSum432 q s p i j c P hn hV,
    rawTopNativePinnedPhysicalPolarSum432 q s p i j c P hm hV]
  apply Finset.sum_congr rfl
  intro z hz
  exact rawTopNativeCrossPeriodCovPolar432 P hn hm q z p i j c hQ (hPath z hz)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePinnedPhysicalPolarSumEventually432
