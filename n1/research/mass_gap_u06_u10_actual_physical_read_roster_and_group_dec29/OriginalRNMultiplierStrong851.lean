import XuGap.OriginalRNMultiplierGroup851
import Mathlib.Topology.UniformSpace.UniformApproximation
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
  (A:ℕ→H→L[ℂ]H) (a:ℕ→K→L[ℂ]K) (c:L→ℕ→K→L[ℂ]K)
  (hRead:∀ n,OriginalRNReadEq851 B R (A n) (a n))
  (hU:∀ g n,OriginalRNReadEq851 B R ((W g:H→L[ℂ]H)*A n) (c g n))
  (hApprox:∀ v:K,Tendsto (fun n=>a n v) atTop (𝓝 v))
  (u:L→K≃ₗᵢ[ℂ]K) (hu:∀ g v,Tendsto (fun n=>c g n v) atTop (𝓝 (u g v)))

include hR hU in
omit [CompleteSpace H] [CompleteSpace K] [Group L] in
theorem originalRNMultiplierApproxContinuous851
    (hCU:∀ n,Continuous (fun g:L=>(W g:H→L[ℂ]H)*A n)) (n:ℕ) (v:K):
    Continuous (fun g=>c g n v):=by
  have hc:Continuous (fun g=>R ⟨(W g:H→L[ℂ]H)*A n,(hU g n).choose⟩):=
    hR.comp ((hCU n).subtype_mk _)
  have he (g:L):R ⟨(W g:H→L[ℂ]H)*A n,(hU g n).choose⟩=c g n:=
    (hU g n).choose_spec
  simp_rw [he] at hc
  exact hc.clm_apply continuous_const

include hMul hP hAdd hSmul hA hS hStar hSR hOne hProd hRead hU hApprox hu in
omit [TopologicalSpace L] in
theorem originalRNMultiplierUniform851 (v:K):
    TendstoUniformly (fun n (g:L)=>c g n v) (fun g=>u g v) atTop:=by
  rw [Metric.tendstoUniformly_iff]
  intro e he
  have h1 (n:ℕ):c 1 n=a n:=by
    have hh:=hU 1 n
    rw [hOne,one_mul] at hh
    obtain ⟨hm,hr⟩:=hh
    obtain ⟨hm',hr'⟩:=hRead n
    exact hr.symm.trans hr'
  filter_upwards [Metric.tendsto_nhds.mp (hApprox v) e he] with n hn g
  have hh:=originalRNMultiplierDenseProduct851 B R hMul hP hAdd hSmul hA hS hStar hSR W hProd A a c hRead hU hApprox
    (fun g=>(u g).toLinearIsometry) hu g 1 n v
  change u g (c 1 n v)=c (g*1) n v at hh
  rw [h1,mul_one] at hh
  rw [←hh,(u g).isometry.dist_eq]
  simpa only [dist_comm] using hn

include hR hMul hP hAdd hSmul hA hS hStar hSR hOne hProd hRead hU hApprox hu in
theorem originalRNMultiplierStrong851
    (hCU:∀ n,Continuous (fun g:L=>(W g:H→L[ℂ]H)*A n)) (v:K):
    Continuous (fun g=>u g v):=
  (originalRNMultiplierUniform851 B R hMul hP hAdd hSmul hA hS hStar hSR W hOne hProd A a c hRead hU hApprox u hu v).continuous
    (Eventually.of_forall fun n=>originalRNMultiplierApproxContinuous851 B R hR W A c hU hCU n v)

include hMul hP hRead hU hApprox hu in
omit [CompleteSpace H] [Group L] [TopologicalSpace L] in
theorem originalRNMultiplierRegistered851 (g:L) (d:K→L[ℂ]K)
    (hW:OriginalRNReadEq851 B R (W g:H→L[ℂ]H) d) (v:K):u g v=d v:=by
  have hE (n:ℕ):c g n=d*a n:=by
    obtain ⟨h1,h2⟩:=hU g n
    obtain ⟨h1',h2'⟩:=originalRNReadEq_mul851 B R hMul hP hW (hRead n)
    exact h2.symm.trans h2'
  have hLim:=d.continuous.continuousAt.tendsto.comp (hApprox v)
  have hL:=hu g v
  simp_rw [hE,ContinuousLinearMap.mul_apply] at hL
  exact tendsto_nhds_unique hL hLim

#print axioms originalRNMultiplierApproxContinuous851
#print axioms originalRNMultiplierUniform851
#print axioms originalRNMultiplierStrong851
#print axioms originalRNMultiplierRegistered851
end
end XuGap
