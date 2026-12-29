import XuGap.ActualOriginalWindowGaugeCompletedInverse
namespace XuGap
noncomputable section
open Matrix
open scoped Matrix
variable {b s m p:Type} [Fintype b] [Fintype s] [Fintype m] [DecidableEq b] [DecidableEq s] [DecidableEq m]
/-- Literal original gauge (1) completed covariance tested by the
same physical curl equals its true transverse restriction. The
longitudinal completion cancels on physical curl, not through an
assumed equality of all fine gauge coordinates. -/
theorem actualWindowGaugeCompletedCurl
    (H:Matrix b b ℝ) (df:Matrix b s ℝ) (V:Matrix b m ℝ) (Li:Matrix s s ℝ)
    (hLi:Li*(df.transpose*df)=1) (hH:H.PosSemidef) (hHd:H*df=0)
    (hker:∀u:b→ℝ,originalRealQuadratic944 H u=0→∃ φ:s→ℝ,u=df.mulVec φ)
    (hV:Function.Injective V.mulVec) (htr:df.transpose*V=0)
    (hVS:∀ u:b→ℝ,df.transpose.mulVec u=0→∃ z:m→ℝ,V.mulVec z=u)
    (d:Matrix p b ℝ) (hd:d*df=0):
    d*(H+df*df.transpose)⁻¹*d.transpose=
      (d*V)*(V.transpose*H*V)⁻¹*(d*V).transpose:=by
  let Q:=H+df*df.transpose
  let K:=V.transpose*H*V
  have ht:df.transpose*d.transpose=0:=by
    have he:=congrArg Matrix.transpose hd
    simpa only [Matrix.transpose_mul,Matrix.transpose_zero] using he
  have hv(j:p):df.transpose.mulVec (d j)=0:=by
    ext i
    simpa only [Matrix.mulVec,dotProduct,←Matrix.mul_apply,Matrix.transpose_apply,Matrix.zero_apply] using congrFun (congrFun ht i) j
  have hM:Q⁻¹*d.transpose=V*K⁻¹*V.transpose*d.transpose:=by
    ext i j
    have he:=actualWindowGaugeCompletedInverse H df V Li hLi hH hHd hker hV htr hVS (d j) (hv j)
    change Q⁻¹.mulVec (d j)=V.mulVec (K⁻¹.mulVec (V.transpose.mulVec (d j))) at he
    simp only [Matrix.mulVec_mulVec,←Matrix.mul_assoc] at he
    have hi:=congrFun he i
    simpa only [Matrix.mulVec,dotProduct,Matrix.mul_apply,Matrix.transpose_apply] using hi
  change d*Q⁻¹*d.transpose=(d*V)*K⁻¹*(d*V).transpose
  rw [Matrix.mul_assoc,hM,Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]
#print axioms actualWindowGaugeCompletedCurl
end
end XuGap
