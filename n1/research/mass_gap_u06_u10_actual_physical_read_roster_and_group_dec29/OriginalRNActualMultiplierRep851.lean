import XuGap.OriginalRNMultiplierStrong851
namespace XuGap
noncomputable section
open Set Filter Topology
variable {H K L:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Group L] [TopologicalSpace L]
  (B:ℕ→H→L[ℂ]H) (R:closure (range B)→K→L[ℂ]K)
  (hR:Continuous R)
  (hMul:∀ x y:closure (range B),(x:H→L[ℂ]H)*(y:H→L[ℂ]H)∈closure (range B))
  (hP:∀ x y:closure (range B),R ⟨(x:H→L[ℂ]H)*(y:H→L[ℂ]H),hMul x y⟩=R x*R y)
  (hAdd:∀ (x y:closure (range B)),(x:H→L[ℂ]H)+(y:H→L[ℂ]H)∈closure (range B))
  (hSmul:∀ (c:ℂ) (x:closure (range B)),c•(x:H→L[ℂ]H)∈closure (range B))
  (hA:∀ x y:closure (range B),R ⟨(x:H→L[ℂ]H)+(y:H→L[ℂ]H),hAdd x y⟩=R x+R y)
  (hS:∀ (c:ℂ) (x:closure (range B)),R ⟨c•(x:H→L[ℂ]H),hSmul c x⟩=c•R x)
  (hStar:∀ x:closure (range B),star (x:H→L[ℂ]H)∈closure (range B))
  (hSR:∀ x:closure (range B),R ⟨star (x:H→L[ℂ]H),hStar x⟩=star (R x))
  (W:L→H≃ₗᵢ[ℂ]H)
  (hOne:(W 1:H→L[ℂ]H)=1)
  (hProd:∀ g h,(W g:H→L[ℂ]H)*(W h:H→L[ℂ]H)=(W (g*h):H→L[ℂ]H))
  (A:ℕ→H→L[ℂ]H)
  (hMem:∀ n,A n∈closure (range B))
  (hUMem:∀ g n,(W g:H→L[ℂ]H)*A n∈closure (range B))
  (hCU:∀ n,Continuous (fun g:L=>(W g:H→L[ℂ]H)*A n))
  (hApprox:∀ v:K,Tendsto (fun n=>R ⟨A n,hMem n⟩ v) atTop (𝓝 v))

include hR hMul hP hAdd hSmul hA hS hStar hSR hOne hProd hCU hMem hApprox in
/-- Actual integrated-group approximate units define the same physical
unitary on every group element. This derives strong continuity and
all registered original unitary reads, with no independent fiber group. -/
theorem originalRNActualMultiplierRep851:
    ∃ u:L→K≃ₗᵢ[ℂ]K,
      (∀ g v,Tendsto (fun n=>R ⟨(W g:H→L[ℂ]H)*A n,hUMem g n⟩ v) atTop (𝓝 (u g v)))∧
      (∀ v,u 1 v=v)∧(∀ g h v,u g (u h v)=u (g*h) v)∧
      (∀ v:K,Continuous (fun g=>u g v))∧
      (∀ (g:L) (h:(W g:H→L[ℂ]H)∈closure (range B)),(u g:K→L[ℂ]K)=R ⟨W g,h⟩):=by
  let a:=fun n=>R ⟨A n,hMem n⟩
  let c:=fun g n=>R ⟨(W g:H→L[ℂ]H)*A n,hUMem g n⟩
  have hRead (n:ℕ):OriginalRNReadEq851 B R (A n) (a n):=⟨hMem n,rfl⟩
  have hU (g:L) (n:ℕ):OriginalRNReadEq851 B R ((W g:H→L[ℂ]H)*A n) (c g n):=⟨hUMem g n,rfl⟩
  obtain ⟨u,hu,h1,hp⟩:=originalRNMultiplierRep851 B R hMul hP hAdd hSmul hA hS hStar hSR W hOne hProd A a c hRead hU hApprox
  refine ⟨u,hu,h1,hp,?_ ,?_⟩
  · exact originalRNMultiplierStrong851 B R hR hMul hP hAdd hSmul hA hS hStar hSR W hOne hProd A a c hRead hU hApprox u hu hCU
  · intro g hg
    ext v
    exact originalRNMultiplierRegistered851 B R hMul hP W A a c hRead hU hApprox u hu g _
      ⟨hg,rfl⟩ v

#print axioms originalRNActualMultiplierRep851
end
end XuGap
