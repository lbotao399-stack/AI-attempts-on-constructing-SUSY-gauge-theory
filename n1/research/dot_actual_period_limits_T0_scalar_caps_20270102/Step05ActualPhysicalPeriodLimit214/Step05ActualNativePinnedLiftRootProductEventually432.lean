import Step05ActualNativePinnedLiftRootProduct432

/-! The actual original finite product of numbered covariant leaves
sharing one physical root has the same total root sum on every large
enough native period. A single pinned numbered occurrence provides
the true finite integer-cover root candidates, then all leaves/slots
fit the same finite noalias box. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators

theorem rawTopNativePinnedPhysicalPolarProductSumEventually432{r:ℕ}(k:Fin r→ℕ)
    (q:∀t:Fin r,Fin (k t)→RawTopNativeLiftedJetSlot432)
    (p:Fin r→List Step)(i j:Fin r→Fin 4)(c:Fin r→Fin 3)(t:Fin r)(s:Fin (k t)):
    ∃P:ℕ,∀(n m:ℕ)[NeZero n][NeZero m],2*P<n→2*P<m→
      (∑x:Site n,rawTopNativePinnedPhysicalPolarProduct432 k q p i j c x)=
      ∑x:Site m,rawTopNativePinnedPhysicalPolarProduct432 k q p i j c x:=by
  classical
  let V:=rawTopNativeLiftedPinnedRoots432 (q t s).1 (p t) (i t) (j t)
  let Q:= (List.ofFn (fun u:Fin r=>(List.ofFn (q u)).map (fun v=>v.1.1))).flatten
  let R:= V.toList.flatMap (fun x=>(List.ofFn (fun u:Fin r=>
    (rawTopNativeLiftedCovDescriptors432 x (p u) (i u) (j u)).map (fun d=>d.1.1))).flatten)
  let D:=(V.toList++Q)++R
  obtain ⟨P,hD⟩:=rawTopNativeLiftedCoordinateListBound432 D
  have hV:∀z∈V,∀a,|z a|≤(P:ℤ):=by
    intro z hz a
    apply hD z
    exact List.mem_append_left _ (List.mem_append_left _ (Finset.mem_toList.mpr hz))
  have hQ:∀u v a,|(q u v).1.1 a|≤(P:ℤ):=by
    intro u v a
    apply hD (q u v).1.1
    apply List.mem_append_left
    apply List.mem_append_right
    apply List.mem_flatten.mpr
    refine ⟨(List.ofFn (q u)).map (fun v=>v.1.1),?_,?_⟩
    · exact List.mem_ofFn.mpr ⟨u,rfl⟩
    · exact List.mem_map.mpr ⟨q u v,List.mem_ofFn.mpr ⟨v,rfl⟩,rfl⟩
  have hPath:∀z∈V,∀u d,d∈rawTopNativeLiftedCovDescriptors432 z (p u) (i u) (j u)→∀a,|d.1.1 a|≤(P:ℤ):=by
    intro z hz u d hd a
    apply hD d.1.1
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨z,Finset.mem_toList.mpr hz,?_⟩
    apply List.mem_flatten.mpr
    refine ⟨(rawTopNativeLiftedCovDescriptors432 z (p u) (i u) (j u)).map (fun d=>d.1.1),?_,?_⟩
    · exact List.mem_ofFn.mpr ⟨u,rfl⟩
    · exact List.mem_map.mpr ⟨d,hd,rfl⟩
  refine ⟨P,?_⟩
  intro n m _ _ hn hm
  exact rawTopNativePinnedPhysicalPolarProductSumCross432 k q p i j c t s P m hn hm hV hQ hPath

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePinnedPhysicalPolarProductSumEventually432
