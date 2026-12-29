import XuGap.OriginalRNMultiplierPoint851
namespace XuGap
noncomputable section
open Set Filter Topology
variable {H K L:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Group L]
  (B:ℕ→H→L[ℂ]H) (R:closure (range B)→K→L[ℂ]K)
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

include hMul hP hAdd hSmul hA hS hStar hSR hProd hRead hU hApprox in
theorem originalRNMultiplierDenseProduct851
    (u:L→K→ₗᵢ[ℂ]K) (hu:∀ g v,Tendsto (fun n=>c g n v) atTop (𝓝 (u g v)))
    (g h:L) (m:ℕ) (v:K):
    u g (c h m v)=c (g*h) m v:=by
  have hL:=hu g (c h m v)
  have hR:Tendsto (fun n=>c g n (c h m v)) atTop (𝓝 (c (g*h) m v)):=by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hN (n:ℕ):‖c g n (c h m v)-c (g*h) m v‖=‖a n (c h m v)-c h m v‖:=by
      let X: H→L[ℂ]H:=(W h:H→L[ℂ]H)*A m
      have hr1:=originalRNReadEq_mul851 B R hMul hP (hRead n) (hU h m)
      have hr2:=originalRNReadEq_sub851 B R hAdd hSmul hA hS hr1 (hU h m)
      have hr3:=originalRNReadEq_sub851 B R hAdd hSmul hA hS
        (originalRNReadEq_mul851 B R hMul hP (hU g n) (hU h m)) (hU (g*h) m)
      have hEq:((W g:H→L[ℂ]H)*A n)*X-(W (g*h):H→L[ℂ]H)*A m=
        (W g:H→L[ℂ]H)*(A n*X-X):=by
        unfold X
        rw [←hProd]
        noncomm_ring
      change OriginalRNReadEq851 B R (((W g:H→L[ℂ]H)*A n)*X-(W (g*h):H→L[ℂ]H)*A m)
        (c g n*c h m-c (g*h) m) at hr3
      rw [hEq] at hr3
      simpa only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply] using
        originalRNReadMultiplierNorm851 B R hMul hP hStar hSR (W g) hr2 hr3 v
    simp_rw [hN]
    simpa only [sub_self,norm_zero] using ((hApprox (c h m v)).sub_const (c h m v)).norm
  exact tendsto_nhds_unique hL hR

include hOne hRead hU hApprox in
omit [CompleteSpace H] in
theorem originalRNMultiplierOne851 (u:L→K→ₗᵢ[ℂ]K)
    (hu:∀ g v,Tendsto (fun n=>c g n v) atTop (𝓝 (u g v))) (v:K):u 1 v=v:=by
  have he (n:ℕ):c 1 n=a n:=by
    have hh:=hU 1 n
    rw [hOne,one_mul] at hh
    obtain ⟨hm,hr⟩:=hh
    obtain ⟨hm',hr'⟩:=hRead n
    exact hr.symm.trans hr'
  exact tendsto_nhds_unique (hu 1 v) (by simpa only [he] using hApprox v)

include hMul hP hAdd hSmul hA hS hStar hSR hOne hProd hRead hU hApprox in
theorem originalRNMultiplierRep851:
    ∃ u:L→K≃ₗᵢ[ℂ]K,
      (∀ g v,Tendsto (fun n=>c g n v) atTop (𝓝 (u g v)))∧
      (∀ v,u 1 v=v)∧(∀ g h v,u g (u h v)=u (g*h) v):=by
  choose u hu using fun g=>originalRNMultiplierPoint851 B R hMul hP hAdd hSmul hA hS hStar hSR
    (W g) A a (c g) hRead (hU g) hApprox
  have h1:=originalRNMultiplierOne851 B R W hOne A a c hRead hU hApprox u hu
  have hp (g h:L) (v:K):u g (u h v)=u (g*h) v:=by
    have hl: Tendsto (fun n=>u g (c h n v)) atTop (𝓝 (u g (u h v))):=
      (u g).continuous.continuousAt.tendsto.comp (hu h v)
    simp_rw [originalRNMultiplierDenseProduct851 B R hMul hP hAdd hSmul hA hS hStar hSR W hProd A a c hRead hU hApprox u hu] at hl
    exact tendsto_nhds_unique hl (hu (g*h) v)
  let E (g:L):K≃ₗᵢ[ℂ]K:={
    toLinearEquiv:={
      toLinearMap:=(u g).toLinearMap
      invFun:=u g⁻¹
      left_inv:=fun v=>by change u g⁻¹ (u g v)=v;rw [hp,inv_mul_cancel,h1]
      right_inv:=fun v=>by change u g (u g⁻¹ v)=v;rw [hp,mul_inv_cancel,h1] }
    norm_map':=(u g).norm_map }
  exact ⟨E,hu,h1,hp⟩

#print axioms originalRNMultiplierDenseProduct851
#print axioms originalRNMultiplierOne851
#print axioms originalRNMultiplierRep851
end
end XuGap
