import XuGap.OriginalRNMultiplierGroup851
namespace XuGap
noncomputable section
open Set Filter Topology
variable {H K L:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (B:ℕ→H→L[ℂ]H) (R:closure (range B)→K→L[ℂ]K)
  (hMul:∀ x y:closure (range B),(x:H→L[ℂ]H)*(y:H→L[ℂ]H)∈closure (range B))
  (hP:∀ x y:closure (range B),R ⟨(x:H→L[ℂ]H)*(y:H→L[ℂ]H),hMul x y⟩=R x*R y)
  (W:L→H≃ₗᵢ[ℂ]H) (A:ℕ→H→L[ℂ]H) (c:L→ℕ→K→L[ℂ]K)
  (hU:∀ g n,OriginalRNReadEq851 B R ((W g:H→L[ℂ]H)*A n) (c g n))
  (u:L→K≃ₗᵢ[ℂ]K) (hu:∀ g v,Tendsto (fun n=>c g n v) atTop (𝓝 (u g v)))
  (E:H→L[ℂ]H) (e:K→L[ℂ]K) (hE:OriginalRNReadEq851 B R E e)
  (hGround:∀ g n,(W g:H→L[ℂ]H)*A n*E=E)

include hMul hP hU hu hE hGround in
omit [CompleteSpace H] in
theorem originalRNMultiplierGround851 (v:K) (hv:e v=v) (g:L):u g v=v:=by
  have he (n:ℕ):c g n*e=e:=by
    have h:=originalRNReadEq_mul851 B R hMul hP (hU g n) hE
    rw [hGround] at h
    obtain ⟨hm,hr⟩:=h
    obtain ⟨hm',hr'⟩:=hE
    exact hr.symm.trans hr'
  have hv' (n:ℕ):c g n v=v:=by
    have hh:=congrArg (fun F:K→L[ℂ]K=>F v) (he n)
    change c g n (e v)=e v at hh
    rwa [hv] at hh
  have ht:=hu g v
  simp_rw [hv'] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

#print axioms originalRNMultiplierGround851
end
end XuGap
