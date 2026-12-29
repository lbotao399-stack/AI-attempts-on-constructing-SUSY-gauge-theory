import XuGap.OriginalRNReadMultiplierNorm851
namespace XuGap
noncomputable section
open Set Filter Topology
variable {H K:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (B:ℕ→H→L[ℂ]H) (R:closure (range B)→K→L[ℂ]K)
  (hMul:∀ x y:closure (range B),(x:H→L[ℂ]H)*(y:H→L[ℂ]H)∈closure (range B))
  (hP:∀ x y:closure (range B),R ⟨(x:H→L[ℂ]H)*(y:H→L[ℂ]H),hMul x y⟩=R x*R y)
  (hAdd:∀ (x y:closure (range B)),(x:H→L[ℂ]H)+(y:H→L[ℂ]H)∈closure (range B))
  (hSmul:∀ (c:ℂ) (x:closure (range B)),c•(x:H→L[ℂ]H)∈closure (range B))
  (hA:∀ x y:closure (range B),R ⟨(x:H→L[ℂ]H)+(y:H→L[ℂ]H),hAdd x y⟩=R x+R y)
  (hS:∀ (c:ℂ) (x:closure (range B)),R ⟨c•(x:H→L[ℂ]H),hSmul c x⟩=c•R x)
  (hStar:∀ x:closure (range B),star (x:H→L[ℂ]H)∈closure (range B))
  (hSR:∀ x:closure (range B),R ⟨star (x:H→L[ℂ]H),hStar x⟩=star (R x))
  (U:H≃ₗᵢ[ℂ]H)
  (A:ℕ→H→L[ℂ]H) (a:ℕ→K→L[ℂ]K) (c:ℕ→K→L[ℂ]K)
  (hRead:∀ n,OriginalRNReadEq851 B R (A n) (a n))
  (hU:∀ n,OriginalRNReadEq851 B R ((U:H→L[ℂ]H)*A n) (c n))
  (hApprox:∀ v:K,Tendsto (fun n=>a n v) atTop (𝓝 v))

include hMul hP hAdd hSmul hA hS hStar hSR hRead hU in
theorem originalRNMultiplierDist851 (m n:ℕ) (v:K):
    dist (c m v) (c n v)=dist (a m v) (a n v):=by
  have h1:=originalRNReadEq_sub851 B R hAdd hSmul hA hS (hRead m) (hRead n)
  have h2:=originalRNReadEq_sub851 B R hAdd hSmul hA hS (hU m) (hU n)
  rw [←mul_sub] at h2
  simpa only [dist_eq_norm,ContinuousLinearMap.sub_apply] using
    originalRNReadMultiplierNorm851 B R hMul hP hStar hSR U h1 h2 v

include hMul hP hAdd hSmul hA hS hStar hSR hRead hU hApprox in
theorem originalRNMultiplierPoint851:
    ∃ u:K→ₗᵢ[ℂ]K,∀ v:K,Tendsto (fun n=>c n v) atTop (𝓝 (u v)):=by
  have hC (v:K):CauchySeq (fun n=>c n v):=by
    rw [Metric.cauchySeq_iff]
    intro e he
    obtain ⟨N,hN⟩:=Metric.cauchySeq_iff.mp (hApprox v).cauchySeq e he
    refine ⟨N,fun m hm n hn=>?_⟩
    rw [originalRNMultiplierDist851 B R hMul hP hAdd hSmul hA hS hStar hSR U A a c hRead hU m n v]
    exact hN m hm n hn
  choose u hu using fun v=>cauchySeq_tendsto_of_complete (hC v)
  let L:K→ₗ[ℂ]K:={
    toFun:=u
    map_add':=fun v w=>tendsto_nhds_unique (hu (v+w)) (by simpa only [map_add] using (hu v).add (hu w))
    map_smul':=fun z v=>tendsto_nhds_unique (hu (z•v)) (by simpa only [map_smul] using (hu v).const_smul z) }
  refine ⟨⟨L,?_⟩,hu⟩
  intro v
  change ‖u v‖=‖v‖
  have he:∀ n,‖c n v‖=‖a n v‖:=fun n=>originalRNReadMultiplierNorm851 B R hMul hP hStar hSR U (hRead n) (hU n) v
  exact tendsto_nhds_unique (hu v).norm (by simpa only [he] using (hApprox v).norm)

#print axioms originalRNMultiplierDist851
#print axioms originalRNMultiplierPoint851
end
end XuGap
