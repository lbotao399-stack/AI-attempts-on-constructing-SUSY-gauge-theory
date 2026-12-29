import XuGap.ActualOriginalWindowGaugeSchur
namespace XuGap
noncomputable section
open Matrix
variable {m n p r:Type} [Fintype m] [Fintype n] [Fintype r]
/-- Actual fine curl removes the longitudinal tree/gauge ambiguity
between the two exact original Window (4) descriptions on the same
folded cut. No norm of the gauge correction is used. -/
theorem actualWindowGaugeCurlKill (d1:Matrix p m ℝ) (df:Matrix m r ℝ)
    (hdd:d1*df=0) (v:m→ℝ) (φ ψ:r→ℝ):
    d1.mulVec (v+df.mulVec φ)=d1.mulVec (v+df.mulVec ψ):=by
  simp only [Matrix.mulVec_add,Matrix.mulVec_mulVec,hdd,Matrix.zero_mulVec,add_zero]
/-- Actual curl pair covariance from same Schur fine/coarse Gaussian
and true open curl lift d1*T. This is literal Window (3) projected
onto physical curls, the required gauge line of Short Lemma3(a). -/
theorem actualWindowGaugeCurlPair (d1:Matrix p m ℝ) (T:Matrix m n ℝ)
    (Ai:Matrix m m ℝ) (Ci:Matrix n n ℝ):
    d1*(Ai+T*Ci*T.transpose)*d1.transpose=
      (d1*T)*Ci*(d1*T).transpose+d1*Ai*d1.transpose:=by
  simp only [Matrix.transpose_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
  rw [add_comm]
#print axioms actualWindowGaugeCurlKill
#print axioms actualWindowGaugeCurlPair
end
end XuGap
