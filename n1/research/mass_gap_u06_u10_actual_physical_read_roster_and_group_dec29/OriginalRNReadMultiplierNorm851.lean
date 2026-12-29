import XuGap.OriginalRNClosureGrade851
namespace XuGap
noncomputable section
open Set
open scoped InnerProductSpace
variable {H K:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (B:ℕ→H→L[ℂ]H) (R:closure (range B)→K→L[ℂ]K)
  (hMul:∀ x y:closure (range B),(x:H→L[ℂ]H)*(y:H→L[ℂ]H)∈closure (range B))
  (hP:∀ x y:closure (range B),R ⟨(x:H→L[ℂ]H)*(y:H→L[ℂ]H),hMul x y⟩=R x*R y)
  (hStar:∀ x:closure (range B),star (x:H→L[ℂ]H)∈closure (range B))
  (hS:∀ x:closure (range B),R ⟨star (x:H→L[ℂ]H),hStar x⟩=star (R x))

include hStar hS in
theorem originalRNReadEq_star851 {a:H→L[ℂ]H} {b:K→L[ℂ]K}
    (h:OriginalRNReadEq851 B R a b):
    OriginalRNReadEq851 B R (star a) (star b):=by
  obtain ⟨ha,hb⟩:=h
  exact ⟨hStar ⟨a,ha⟩,(hS ⟨a,ha⟩).trans (congrArg star hb)⟩

include hMul hP hStar hS in
/-- Multiplying an original group-algebra element by an original
unitary is exactly isometric in the selected vector norm whenever
both actual products are in the same closure. -/
theorem originalRNReadMultiplierNorm851 (U:H≃ₗᵢ[ℂ]H)
    {a:H→L[ℂ]H} {b c:K→L[ℂ]K}
    (h:OriginalRNReadEq851 B R a b) (hc:OriginalRNReadEq851 B R ((U:H→L[ℂ]H)*a) c) (v:K):
    ‖c v‖=‖b v‖:=by
  have hU:star (U:H→L[ℂ]H)*(U:H→L[ℂ]H)=1:=by
    rw [ContinuousLinearMap.star_eq_adjoint,LinearIsometryEquiv.adjoint_eq_symm]
    ext x
    exact U.symm_apply_apply x
  have h1:=originalRNReadEq_mul851 B R hMul hP (originalRNReadEq_star851 B R hStar hS h) h
  have h2:=originalRNReadEq_mul851 B R hMul hP (originalRNReadEq_star851 B R hStar hS hc) hc
  have hEq:star ((U:H→L[ℂ]H)*a)*((U:H→L[ℂ]H)*a)=star a*a:=by
    rw [star_mul]
    calc
      _=star a*(star (U:H→L[ℂ]H)*(U:H→L[ℂ]H))*a:=by noncomm_ring
      _=_:=by rw [hU,mul_one]
  rw [hEq] at h2
  obtain ⟨ha,hb⟩:=h1
  obtain ⟨ha',hb'⟩:=h2
  have he:star c*c=star b*b:=hb'.symm.trans hb
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hi:=congrArg (fun E:K→L[ℂ]K=>RCLike.re ⟪v,E v⟫_ℂ) he
  simpa only [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq] using hi

#print axioms originalRNReadEq_star851
#print axioms originalRNReadMultiplierNorm851
end
end XuGap
