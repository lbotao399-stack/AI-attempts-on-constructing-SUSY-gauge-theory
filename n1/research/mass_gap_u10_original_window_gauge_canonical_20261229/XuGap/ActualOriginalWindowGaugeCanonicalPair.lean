import XuGap.ActualOriginalWindowGaugeFinePrincipal
namespace XuGap
noncomputable section
open Matrix
open scoped Matrix
variable {a m n r p:Type} [Fintype a] [Fintype m] [Fintype n] [Fintype r]
 [DecidableEq a] [DecidableEq m] [DecidableEq n] [DecidableEq r]
/-- Literal original Window (2)–(4) same physical curl pair with
canonical inverse Schur data from the original Kf,Qr,dc,α. All
joint, fine, coarse and transverse positivity and inverse identities
are derived from actual original finite cut gauge nullity and
coordinate geometry. No fitted covariance or inverse is assumed. -/
theorem actualWindowGaugeCanonicalPair
    (e:(a⊕n)≃m⊕(n⊕r))
    (Kf:Matrix a a ℝ) (Qr:Matrix n a ℝ) (V:Matrix a m ℝ) (G:Matrix a r ℝ)
    (dc:Matrix n r ℝ) (Li:Matrix r r ℝ)
    (hLi:Li*(dc.transpose*dc)=1)
    (hKf:Kf.PosSemidef) (hg:Kf*G=0)
    (hker:∀ u:a→ℝ,originalRealQuadratic944 Kf u=0→∃ f:r→ℝ,u=G.mulVec f)
    (hVG:Function.Injective (fun z:(m→ℝ)×(r→ℝ)=>V.mulVec z.1+G.mulVec z.2))
    (hG:Qr*G=dc)
    (d1:Matrix p a ℝ) (hd1:d1*G=0)
    (α:ℝ) (hα:0<α) (i j:p):
    let A:=Kf+α • (Qr.transpose*Qr)
    let X:=α • Qr.transpose
    let D:=α • (1:Matrix n n ℝ)+dc*dc.transpose
    let T:=A⁻¹*X
    let C:=D-X.transpose*A⁻¹*X
    let K:=V.transpose*Kf*V
    ((d1*T)*C⁻¹*(d1*T).transpose+d1*A⁻¹*d1.transpose) i j=
      ((d1*V)*K⁻¹*(d1*V).transpose) i j:=by
  let A:=Kf+α • (Qr.transpose*Qr)
  let X:=α • Qr.transpose
  let D:=α • (1:Matrix n n ℝ)+dc*dc.transpose
  let T:=A⁻¹*X
  let C:=D-X.transpose*A⁻¹*X
  let K:=V.transpose*Kf*V
  have hs:Kf.transpose=Kf:=by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hKf.1
  have hQ:=actualWindowGaugeCutCoercive Kf Qr G dc Li hLi hKf hker hG α hα
  change (Matrix.fromBlocks A (-X) (-X.transpose) D).PosDef at hQ
  have hAp:=actualWindowGaugeFinePrincipal A D X hQ
  have hAi:A*A⁻¹=1:=Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hAp.isUnit)
  have hAT:A*T=X:=by dsimp [T];rw [←Matrix.mul_assoc,hAi,Matrix.one_mul]
  have hAs:A.transpose=A:=by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hAp.1
  have hTA:T.transpose*A=X.transpose:=by
    have he:=congrArg Matrix.transpose hAT
    simpa only [Matrix.transpose_mul,hAs] using he
  have hC:C=D-T.transpose*A*T:=by
    change D-X.transpose*A⁻¹*X=_
    rw [hTA]
    simp [T,Matrix.mul_assoc]
  have hCp: C.PosDef:=(actualWindowGaugeCutBlocks A D C X T hAT hTA hC hQ).2
  have hCi:C*C⁻¹=1:=Matrix.mul_nonsing_inv C ((Matrix.isUnit_iff_isUnit_det C).mp hCp.isUnit)
  have hK:K.PosDef:=actualWindowGaugeTransversePositive Kf V G hKf hg hker hVG
  have hKi:K*K⁻¹=1:=Matrix.mul_nonsing_inv K ((Matrix.isUnit_iff_isUnit_det K).mp hK.isUnit)
  exact actualWindowGaugeExactPair e Kf Qr V G dc Li hLi hVG hs hg hG K⁻¹ hK hKi d1 hd1 α hα
    A A⁻¹ D C C⁻¹ X T rfl rfl rfl hAT hTA hC hAi hCi hAp hCp i j
#print axioms actualWindowGaugeCanonicalPair
end
end XuGap
