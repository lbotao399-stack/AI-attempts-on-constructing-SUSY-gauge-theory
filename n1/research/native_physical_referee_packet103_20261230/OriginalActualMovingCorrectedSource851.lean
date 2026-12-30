import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic

/-! Original MovingObserver Sources(1)-(2) and heightwise covariance.
A is literal H(H+h²)^−1, Q is complement of full uncut Gram,
K is inverse of QAQ on ran Q extended by zero. No commutation
between the original sharp height covariance and Gram projection. -/
namespace XuGap.ActualMovingCorrectedSource851
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {I J R S:Type}[Fintype I][DecidableEq I][Fintype J]
  [Fintype R][Fintype S]
variable (Q A K:Matrix I I ℂ)

def corrected (F:Matrix R I ℂ):Matrix R I ℂ:=
  F-F*Q*K*Q*A

theorem actualCorrectedKillsComplement (F:Matrix R I ℂ)
    (hQ:Q*Q=Q)(hK:K*(Q*A*Q)=Q):
    corrected Q A K F*Q=0:=by
  unfold corrected
  rw [Matrix.sub_mul]
  have h:F*Q*K*Q*A*Q=F*Q*(K*(Q*A*Q)):=by simp only [Matrix.mul_assoc]
  rw [h,hK,Matrix.mul_assoc,hQ,sub_self]

theorem actualEarlierRowFixed (F:Matrix R I ℂ)(P:Matrix I I ℂ)
    (hPQ:P+Q=1)(hF:F*P=F):
    corrected Q A K F=F:=by
  have h:Q=1-P:=eq_sub_of_add_eq' hPQ
  have hFQ:F*Q=0:=by rw [h,Matrix.mul_sub,Matrix.mul_one,hF,sub_self]
  simp [corrected,hFQ]

theorem actualCorrectedNorm (F:Matrix R I ℂ)
    (hQ:‖Q‖≤1)(hA:‖A‖≤1)(hK:‖K‖≤4):
    ‖corrected Q A K F‖≤5*‖F‖:=by
  have h1:‖F*Q‖≤‖F‖:= (Matrix.l2_opNorm_mul F Q).trans (by nlinarith [norm_nonneg F])
  have h2:‖F*Q*K‖≤4*‖F‖:= (Matrix.l2_opNorm_mul (F*Q) K).trans
    (by nlinarith [norm_nonneg (F*Q),norm_nonneg K,norm_nonneg F,mul_le_mul h1 hK (norm_nonneg K) (norm_nonneg F)])
  have h3:‖F*Q*K*Q‖≤4*‖F‖:= (Matrix.l2_opNorm_mul (F*Q*K) Q).trans
    (by nlinarith [norm_nonneg (F*Q*K),norm_nonneg Q,norm_nonneg F,mul_le_mul h2 hQ (norm_nonneg Q) (by positivity : 0≤4*‖F‖)])
  have h4:‖F*Q*K*Q*A‖≤4*‖F‖:= (Matrix.l2_opNorm_mul (F*Q*K*Q) A).trans
    (by nlinarith [norm_nonneg (F*Q*K*Q),norm_nonneg A,norm_nonneg F,mul_le_mul h3 hA (norm_nonneg A) (by positivity : 0≤4*‖F‖)])
  unfold corrected
  exact (norm_sub_le _ _).trans (by linarith)

omit Q A K in
/-- BB^+ polar Q_t compressed covariance at each literal original
height. The sharp height operator Kheight is arbitrary fixed physical
matrix, and need NOT commute with P. -/
theorem actualHeightCompression (polar:Matrix J I ℂ)(P Kheight:Matrix I I ℂ)
    (F:Matrix R I ℂ)(G:Matrix S I ℂ)
    (hP:polarᴴ*polar=P)(hF:F*P=F)(hG:G*P=G):
    (F*polarᴴ)*(polar*Kheight*polarᵀ)*(G*polarᴴ)ᵀ=F*Kheight*Gᵀ:=by
  have h:(F*polarᴴ)*(polar*Kheight*polarᵀ)*(G*polarᴴ)ᵀ=
      ((F*(polarᴴ*polar))*Kheight)*(G*(polarᴴ*polar))ᵀ:=by
    simp only [Matrix.transpose_mul,Matrix.mul_assoc]
  rw [h,hP,hF,hG]
end
end XuGap.ActualMovingCorrectedSource851
#print axioms XuGap.ActualMovingCorrectedSource851.actualCorrectedKillsComplement
#print axioms XuGap.ActualMovingCorrectedSource851.actualEarlierRowFixed
#print axioms XuGap.ActualMovingCorrectedSource851.actualCorrectedNorm
#print axioms XuGap.ActualMovingCorrectedSource851.actualHeightCompression
