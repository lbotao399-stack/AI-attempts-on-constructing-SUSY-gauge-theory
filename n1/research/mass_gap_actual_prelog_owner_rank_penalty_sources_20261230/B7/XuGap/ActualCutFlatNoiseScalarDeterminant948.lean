import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

/-! Exact determinant ratio for original no-hole cut-flat Gram at one
current noise stiffness. The cut coarse kernel is defined from the
SAME precision inverse and rooted predictor; no uncut substitution. -/
noncomputable section
namespace XuGap.ActualCutFlatNoiseScalarDeterminant948
open Matrix
open scoped Matrix
variable {F C:Type*}[Fintype F][Fintype C][DecidableEq F][DecidableEq C]

def cutEffective (Hi:Matrix F F ℝ)(Q:Matrix C F ℝ)(κ:ℝ):Matrix C C ℝ:=
  κ • (1:Matrix C C ℝ) - κ^2 • (Q*Hi*Qᵀ)

omit [DecidableEq F] [Fintype C] in
theorem actual_cut_coarse_read (Hi:Matrix F F ℝ)(Q:Matrix C F ℝ)(κ:ℝ)(hκ:κ≠0):
    Q*Hi*Qᵀ=κ⁻¹ • (1:Matrix C C ℝ)-(κ⁻¹)^2 • cutEffective Hi Q κ:=by
  ext i j
  simp only [cutEffective,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  field_simp
  ring

omit [Fintype F] [DecidableEq F] [Fintype C] in
theorem actual_cut_relative_factor (M:Matrix C C ℝ)(κ κ':ℝ)(hκ:κ≠0)(hκ':κ'≠0):
    (1:Matrix C C ℝ)+(κ'-κ) • (κ⁻¹ • (1:Matrix C C ℝ)-(κ⁻¹)^2 • M)=
      (κ'/κ) • (1-(κ⁻¹-κ'⁻¹) • M):=by
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  field_simp
  ring

theorem actual_cut_noise_det_ratio (H Hi:Matrix F F ℝ)(Q:Matrix C F ℝ)
    (κ κ':ℝ)(hκ:κ≠0)(hκ':κ'≠0)(hHi:H*Hi=1):
    Matrix.det (H+(κ'-κ) • (Qᵀ*Q))=
      Matrix.det H*(κ'/κ)^(Fintype.card C)*
        Matrix.det (1-(κ⁻¹-κ'⁻¹) • cutEffective Hi Q κ):=by
  have hf:H+(κ'-κ) • (Qᵀ*Q)=H*(1+(Hi*Qᵀ)*((κ'-κ) • Q)):=by
    rw [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,Matrix.mul_smul,
      ←Matrix.mul_assoc H (Hi*Qᵀ) Q,←Matrix.mul_assoc H Hi Qᵀ,hHi,Matrix.one_mul]
  rw [hf,Matrix.det_mul,Matrix.det_one_add_mul_comm,Matrix.smul_mul,←Matrix.mul_assoc Q Hi Qᵀ,
    actual_cut_coarse_read Hi Q κ hκ,actual_cut_relative_factor _ κ κ' hκ hκ',
    Matrix.det_smul,mul_assoc]

end XuGap.ActualCutFlatNoiseScalarDeterminant948
end
#print axioms XuGap.ActualCutFlatNoiseScalarDeterminant948.actual_cut_coarse_read
#print axioms XuGap.ActualCutFlatNoiseScalarDeterminant948.actual_cut_relative_factor
#print axioms XuGap.ActualCutFlatNoiseScalarDeterminant948.actual_cut_noise_det_ratio
