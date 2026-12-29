import XuGap.ActualOriginalWindowGaugeStationaryEnergy
namespace XuGap
set_option maxHeartbeats 2000000
noncomputable section
open Matrix
open scoped Matrix BigOperators
variable {a n r:Type} [Fintype a] [Fintype n] [Fintype r]
 [DecidableEq a] [DecidableEq n] [DecidableEq r]
/-- Original stationary gauge Hessian preserves exact gradient-only
kernel under the same original rooted block minimizer. The new
coarse Hessian is the literal canonical Kc (before longitudinal
gauge fixing), PSD, with zero energy iff in the true coarse gradient
image. Thus this source property propagates at every actual
stationary step, not an independent Hessian fit. -/
theorem actualWindowGaugeStationaryKernel
    (Kf:Matrix a a ℝ) (Qr:Matrix n a ℝ) (G:Matrix a r ℝ) (dc:Matrix n r ℝ)
    (Li:Matrix r r ℝ) (hLi:Li*(dc.transpose*dc)=1)
    (hKf:Kf.PosSemidef) (hg:Kf*G=0)
    (hker:∀ u:a→ℝ,originalRealQuadratic944 Kf u=0→∃ f:r→ℝ,u=G.mulVec f)
    (hG:Qr*G=dc) (α:ℝ) (hα:0<α):
    let A:=Kf+α • (Qr.transpose*Qr)
    let X:=α • Qr.transpose
    let _T:=A⁻¹*X
    let Kc:=α • (1:Matrix n n ℝ)-X.transpose*A⁻¹*X
    Kc.PosSemidef ∧ Kc*dc=0 ∧
      (∀ B:n→ℝ,originalRealQuadratic944 Kc B=0→∃ f:r→ℝ,B=dc.mulVec f):=by
  let A:=Kf+α • (Qr.transpose*Qr)
  let X:=α • Qr.transpose
  let T:=A⁻¹*X
  let D:=α • (1:Matrix n n ℝ)
  let Kc:=D-X.transpose*A⁻¹*X
  have hQ:=actualWindowGaugeCutCoercive Kf Qr G dc Li hLi hKf hker hG α hα
  change (Matrix.fromBlocks A (-X) (-X.transpose) (D+dc*dc.transpose)).PosDef at hQ
  have hAp:=actualWindowGaugeFinePrincipal A (D+dc*dc.transpose) X hQ
  have hAi:A*A⁻¹=1:=Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hAp.isUnit)
  have hAi':A⁻¹*A=1:=Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hAp.isUnit)
  have hAT:A*T=X:=by dsimp [T];rw [←Matrix.mul_assoc,hAi,Matrix.one_mul]
  have hAs:A.transpose=A:=by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hAp.1
  have hTA:T.transpose*A=X.transpose:=by
    have he:=congrArg Matrix.transpose hAT
    simpa only [Matrix.transpose_mul,hAs] using he
  have hKc:Kc=D-T.transpose*A*T:=by
    change D-X.transpose*A⁻¹*X=_
    rw [hTA]
    simp [T,Matrix.mul_assoc]
  have hE(B:n→ℝ):originalRealQuadratic944 Kc B=
      originalRealQuadratic944 Kf (T.mulVec B)+
        α*((B-Qr.mulVec (T.mulVec B)) ⬝ᵥ (B-Qr.mulVec (T.mulVec B))):=
    actualWindowGaugeStationaryEnergy Kf Qr α T Kc hAT hTA hKc B
  have hPSD:Kc.PosSemidef:=by
    refine ⟨?_,?_⟩
    · change Kcᴴ=Kc
      rw [Matrix.conjTranspose_eq_transpose_of_trivial,hKc]
      simp [D,Matrix.transpose_sub,Matrix.transpose_mul,Matrix.transpose_smul,hAs,Matrix.mul_assoc]
    · intro B
      change 0≤originalRealQuadratic944 Kc B
      rw [hE]
      exact add_nonneg (hKf.2 _) (mul_nonneg hα.le (Finset.sum_nonneg (fun i _=>mul_self_nonneg _)))
  have hAG:A*G=X*dc:=by
    dsimp [A,X]
    simp only [Matrix.add_mul,Matrix.smul_mul,hg,zero_add,Matrix.mul_assoc,hG]
  have hTG:T*dc=G:=by
    have he:A*(T*dc)=A*G:=by rw [←Matrix.mul_assoc,hAT,hAG]
    have he':=congrArg (fun Z=>A⁻¹*Z) he
    simpa only [←Matrix.mul_assoc,hAi',Matrix.one_mul] using he'
  have hKG:Kc*dc=0:=by
    rw [hKc,Matrix.sub_mul,Matrix.mul_assoc (T.transpose*A) T dc,hTG,hTA]
    simp [D,X,smul_mul_assoc,Matrix.transpose_smul,hG]
  refine ⟨hPSD,hKG,?_⟩
  intro B hB
  have he:=hE B
  rw [hB] at he
  have h0:0≤originalRealQuadratic944 Kf (T.mulVec B):=hKf.2 _
  let v:=B-Qr.mulVec (T.mulVec B)
  have hv:0≤v ⬝ᵥ v:=Finset.sum_nonneg (fun i _=>mul_self_nonneg (v i))
  change 0=originalRealQuadratic944 Kf (T.mulVec B)+α*(v ⬝ᵥ v) at he
  have hKzero:originalRealQuadratic944 Kf (T.mulVec B)=0:=by nlinarith
  have hvzero:v ⬝ᵥ v=0:=by nlinarith
  have hv':v=0:=dotProduct_self_eq_zero.mp hvzero
  obtain ⟨f,hf⟩:=hker (T.mulVec B) hKzero
  change B-Qr.mulVec (T.mulVec B)=0 at hv'
  rw [hf,Matrix.mulVec_mulVec,hG] at hv'
  exact ⟨f,sub_eq_zero.mp hv'⟩
#print axioms actualWindowGaugeStationaryKernel
end
end XuGap
