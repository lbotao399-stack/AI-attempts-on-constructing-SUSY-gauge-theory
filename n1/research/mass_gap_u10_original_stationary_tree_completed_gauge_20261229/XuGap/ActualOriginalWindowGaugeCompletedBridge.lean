import XuGap.ActualOriginalWindowGaugeCompletedCurl
namespace XuGap
noncomputable section
open Matrix
open scoped Matrix
variable {a b s m p:Type} [Fintype a] [Fintype b] [Fintype s] [Fintype m] [DecidableEq m]
/-- Actual physical local tree lift differs from the same original
transverse basis only by a gradient. Fine Hessian and curl read
therefore agree exactly in the two actual coordinate charts. -/
theorem actualWindowGaugeCompletedBridge
    (H:Matrix b b ℝ) (df:Matrix b s ℝ) (J:Matrix b a ℝ) (V:Matrix a m ℝ)
    (Vt:Matrix b m ℝ) (P:Matrix s m ℝ) (d:Matrix p b ℝ)
    (hH:H.PosSemidef) (hHd:H*df=0) (hd:d*df=0)
    (hJV:J*V=Vt+df*P):
    ((d*J*V)*(V.transpose*(J.transpose*H*J)*V)⁻¹*(d*J*V).transpose)=
      (d*Vt)*(Vt.transpose*H*Vt)⁻¹*(d*Vt).transpose:=by
  have hs:H.transpose=H:=by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.1
  have hdfH:df.transpose*H=0:=by
    have he:=congrArg Matrix.transpose hHd
    simpa only [Matrix.transpose_mul,hs,Matrix.transpose_zero] using he
  have hK:V.transpose*(J.transpose*H*J)*V=Vt.transpose*H*Vt:=by
    calc
      _=(J*V).transpose*H*(J*V):=by simp only [Matrix.transpose_mul,Matrix.mul_assoc]
      _=(Vt+df*P).transpose*H*(Vt+df*P):=by rw [hJV]
      _=Vt.transpose*H*Vt:=by
        simp only [Matrix.transpose_add,Matrix.transpose_mul,Matrix.add_mul,Matrix.mul_add]
        simp only [Matrix.mul_assoc]
        rw [←Matrix.mul_assoc df.transpose H Vt,hdfH,←Matrix.mul_assoc H df P,hHd]
        simp
  have hL:d*J*V=d*Vt:=by rw [Matrix.mul_assoc,hJV,Matrix.mul_add,←Matrix.mul_assoc,hd,Matrix.zero_mul,add_zero]
  rw [hK,hL]
#print axioms actualWindowGaugeCompletedBridge
end
end XuGap
