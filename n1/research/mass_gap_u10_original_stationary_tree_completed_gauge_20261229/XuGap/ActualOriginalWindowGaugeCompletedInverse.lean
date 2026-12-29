import XuGap.ActualOriginalWindowGaugeCompletedPositive
namespace XuGap
noncomputable section
open Matrix
open scoped Matrix
variable {b s m:Type} [Fintype b] [Fintype s] [Fintype m] [DecidableEq b] [DecidableEq s] [DecidableEq m]
/-- Actual completed covariance of original gauge (1) maps a true
transverse source to the original finite transverse inverse, with
no independently fitted transverse covariance or chosen inverse. -/
theorem actualWindowGaugeCompletedInverse
    (H:Matrix b b ℝ) (df:Matrix b s ℝ) (V:Matrix b m ℝ) (Li:Matrix s s ℝ)
    (hLi:Li*(df.transpose*df)=1) (hH:H.PosSemidef) (hHd:H*df=0)
    (hker:∀u:b→ℝ,originalRealQuadratic944 H u=0→∃ φ:s→ℝ,u=df.mulVec φ)
    (hV:Function.Injective V.mulVec) (htr:df.transpose*V=0)
    (hVS:∀ u:b→ℝ,df.transpose.mulVec u=0→∃ z:m→ℝ,V.mulVec z=u)
    (v:b→ℝ) (hv:df.transpose.mulVec v=0):
    let Q:=H+df*df.transpose
    let K:=V.transpose*H*V
    Q⁻¹.mulVec v=V.mulVec (K⁻¹.mulVec (V.transpose.mulVec v)):=by
  let Q:=H+df*df.transpose
  let K:=V.transpose*H*V
  let w:=Q⁻¹.mulVec v
  have hQ:Q.PosDef:=actualWindowGaugeCompletedPositive H df Li hLi hH hker
  have hs:H.transpose=H:=by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.1
  have hdfH:df.transpose*H=0:=by
    have he:=congrArg Matrix.transpose hHd
    simpa only [Matrix.transpose_mul,hs,Matrix.transpose_zero] using he
  have hQw:Q.mulVec w=v:=by
    dsimp [w]
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit),Matrix.one_mulVec]
  have hQtr:df.transpose*Q=(df.transpose*df)*df.transpose:=by
    dsimp [Q]
    rw [Matrix.mul_add,hdfH,zero_add,Matrix.mul_assoc]
  have hwt:(df.transpose*df).mulVec (df.transpose.mulVec w)=0:=by
    have he:=congrArg df.transpose.mulVec hQw
    rw [Matrix.mulVec_mulVec,hQtr,←Matrix.mulVec_mulVec,hv] at he
    exact he
  have hwt':df.transpose.mulVec w=0:=by
    have he:=congrArg Li.mulVec hwt
    rw [Matrix.mulVec_mulVec,hLi,Matrix.one_mulVec,Matrix.mulVec_zero] at he
    exact he
  obtain ⟨z,hz⟩:=hVS w hwt'
  have hQV:Q*V=H*V:=by
    dsimp [Q]
    rw [Matrix.add_mul,Matrix.mul_assoc,htr,Matrix.mul_zero,add_zero]
  have hK:K.PosDef:=by
    have he:=hQ.conjTranspose_mul_mul_same hV
    rw [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.mul_assoc,hQV,←Matrix.mul_assoc] at he
    exact he
  have hKz:K.mulVec z=V.transpose.mulVec v:=by
    have he:=congrArg V.transpose.mulVec hQw
    rw [←hz,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mul_assoc,hQV,←Matrix.mul_assoc] at he
    exact he
  have hz':z=K⁻¹.mulVec (V.transpose.mulVec v):=by
    have he:=congrArg K⁻¹.mulVec hKz
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul K ((Matrix.isUnit_iff_isUnit_det K).mp hK.isUnit),Matrix.one_mulVec] at he
    exact he
  change w=_
  rw [←hz,hz']
#print axioms actualWindowGaugeCompletedInverse
end
end XuGap
