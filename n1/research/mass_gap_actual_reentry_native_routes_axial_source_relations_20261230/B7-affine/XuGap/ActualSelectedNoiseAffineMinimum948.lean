import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! Exact actual selected affine noise perturbation after the true
original fixed-row A,j extraction: same matrices and Q, no second
source normalization. These are finite real bilinear identities;
complex continuation and actual physical integration are separate. -/
noncomputable section
namespace XuGap.ActualSelectedNoiseAffineMinimum948
open Matrix
open scoped Matrix
variable {F C T:Type*}[Fintype F][Fintype C][Fintype T][DecidableEq F][DecidableEq C]

def noiseOutput (Ai:Matrix F F ℝ)(Q:Matrix C F ℝ):Matrix C C ℝ:=Q*Ai*Qᵀ

omit [Fintype T] [DecidableEq C] in
theorem inverse_current_noise_update (A Ai Aδ Aiδ:Matrix F F ℝ)(Q:Matrix C F ℝ)(δ:ℝ)
    (hA:A*Ai=1)(hAδ:Aδ=A+δ • (Qᵀ*Q))(hAiδ:Aiδ*Aδ=1):
    Aiδ+δ • (Aiδ*Qᵀ*Q*Ai)=Ai:=by
  calc
    _=Aiδ*(A+δ • (Qᵀ*Q))*Ai:=by
      rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc Aiδ A Ai,hA,Matrix.mul_one,
        Matrix.mul_smul,Matrix.smul_mul,←Matrix.mul_assoc Aiδ Qᵀ Q]
    _=Ai:=by rw [←hAδ,hAiδ,Matrix.one_mul]

omit [Fintype T] in
theorem actual_affine_noise_dual_inverse (A Ai Aδ Aiδ:Matrix F F ℝ)(Q:Matrix C F ℝ)(δ:ℝ)
    (hA:A*Ai=1)(hAδ:Aδ=A+δ • (Qᵀ*Q))(hAiδ:Aiδ*Aδ=1):
    (1-δ • noiseOutput Aiδ Q)*(1+δ • noiseOutput Ai Q)=1:=by
  have h:=inverse_current_noise_update A Ai Aδ Aiδ Q δ hA hAδ hAiδ
  have hcross:noiseOutput Aiδ Q+δ • (noiseOutput Aiδ Q*noiseOutput Ai Q)=noiseOutput Ai Q:=by
    unfold noiseOutput
    have he:=congrArg (fun X:Matrix F F ℝ=>Q*X*Qᵀ) h
    simpa only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc] using he
  calc
    _=1+δ • noiseOutput Ai Q-δ • (noiseOutput Aiδ Q+δ • (noiseOutput Aiδ Q*noiseOutput Ai Q)):=by
      rw [Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul]
    _=1:=by rw [hcross]; abel

omit [DecidableEq F] [DecidableEq C] [Fintype T] in
theorem actual_added_affine_square_minimum (A Aδ:Matrix F F ℝ)(Q:Matrix C F ℝ)
    (r:Matrix C T ℝ)(x:Matrix F T ℝ)(δ:ℝ)
    (hδ:Aδ=A+δ • (Qᵀ*Q))(hx:Aδ*x=δ • (Qᵀ*r)):
    xᵀ*A*x+δ • ((r-Q*x)ᵀ*(r-Q*x))=δ • (rᵀ*r)-δ • (rᵀ*(Q*x)):=by
  have hw:xᵀ*A*x+δ • (xᵀ*(Qᵀ*(Q*x)))=δ • (xᵀ*(Qᵀ*r)):=by
    calc
      _=xᵀ*(A+δ • (Qᵀ*Q))*x:=by
        rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
        simp only [Matrix.mul_assoc]
      _=xᵀ*(Aδ*x):=by rw [hδ,Matrix.mul_assoc]
      _=_:=by rw [hx,Matrix.mul_smul]
  rw [Matrix.transpose_sub,Matrix.transpose_mul,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    smul_sub,smul_sub,smul_sub]
  simp only [Matrix.mul_assoc] at hw ⊢
  calc
    _=(xᵀ*(A*x)+δ • (xᵀ*(Qᵀ*(Q*x)))) + δ • (rᵀ*r)-δ • (rᵀ*(Q*x))-δ • (xᵀ*(Qᵀ*r)):=by abel
    _=_:=by rw [hw]; abel

end XuGap.ActualSelectedNoiseAffineMinimum948
end
#print axioms XuGap.ActualSelectedNoiseAffineMinimum948.inverse_current_noise_update
#print axioms XuGap.ActualSelectedNoiseAffineMinimum948.actual_affine_noise_dual_inverse
#print axioms XuGap.ActualSelectedNoiseAffineMinimum948.actual_added_affine_square_minimum
