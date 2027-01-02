import Step05ActualNativeCrossPeriodCovPolar432
import Step05ActualNativeLiftedCoordinateListBound432

/-! Exact old compact leaf numbered coefficient stabilizes on every
fixed finite integer-cover word and literal numbered labels once
periods exceed their actual finite coordinate support. No limit
or fitted replacement of the original physical leaf. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix

theorem rawTopNativeCrossPeriodCovPolarEventually432{k:ℕ}
    (q:Fin k→RawTopNativeLiftedJetSlot432)(x:LiftVector)(p:List Step)(i j:Fin 4)(c:Fin 3):
    ∃P:ℕ,∀(n m:ℕ)[NeZero n][NeZero m],2*P<n→2*P<m→
    rawTopNativePhysicalPolarized432
      (fun A=>rawTopPhysicalCovFaceCoeff432 A (rawTopNativePeriodizeLiftSite432 (n:=n) x) p i j k c)
      (fun t=>rawTopNativePhysicalJetBasis432 (rawTopNativePeriodizeLiftJet432 (n:=n) (q t)))=
    rawTopNativePhysicalPolarized432
      (fun B=>rawTopPhysicalCovFaceCoeff432 B (rawTopNativePeriodizeLiftSite432 (n:=m) x) p i j k c)
      (fun t=>rawTopNativePhysicalJetBasis432 (rawTopNativePeriodizeLiftJet432 (n:=m) (q t))):=by
  classical
  let ds:=rawTopNativeLiftedCovDescriptors432 x p i j
  let L:List LiftVector:=((List.ofFn q).map (fun t=>t.1.1))++ds.map (fun d=>d.1.1)
  obtain ⟨P,hP⟩:=rawTopNativeLiftedCoordinateListBound432 L
  refine ⟨P,?_⟩
  intro n m _ _ hn hm
  have hQ(t:Fin k)(a:Fin 4):|(q t).1.1 a|≤(P:ℤ):=by
    apply hP (q t).1.1
    unfold L
    exact List.mem_append_left _ (List.mem_map.mpr ⟨q t,List.mem_ofFn.mpr ⟨t,rfl⟩,rfl⟩)
  have hPath(d:RawTopNativeLiftedDescriptor432)(hd:d∈rawTopNativeLiftedCovDescriptors432 x p i j)(a:Fin 4):
      |d.1.1 a|≤(P:ℤ):=by
    apply hP d.1.1
    unfold L
    exact List.mem_append_right _ (List.mem_map.mpr ⟨d,hd,rfl⟩)
  exact rawTopNativeCrossPeriodCovPolar432 P hn hm q x p i j c hQ hPath

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCrossPeriodCovPolarEventually432
