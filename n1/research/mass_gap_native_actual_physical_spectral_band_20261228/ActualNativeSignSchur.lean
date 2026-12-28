import XuGap.NativeSchurRowCol947
namespace XuGap.ActualNativeSignSchur
noncomputable section
open scoped Matrix BigOperators
open XuGap.NativeSchurRowCol947
variable {I:Type*} [Fintype I]

def scalarRealCLM (c:ℂ):ℂ→L[ℝ]ℂ:=((c • ContinuousLinearMap.id ℂ ℂ):ℂ→L[ℂ]ℂ).restrictScalars ℝ

theorem scalarRealCLM_apply (c z:ℂ):scalarRealCLM c z=c*z:=rfl

theorem scalarRealCLM_norm (c:ℂ):‖scalarRealCLM c‖≤‖c‖:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  rw [scalarRealCLM_apply,norm_mul]

theorem matrix_schur_energy (B:Matrix I I ℂ) (v:I→ℂ) (C:ℝ) (hC:0≤C)
    (hr:∀ i,∑ j,‖B i j‖≤C) (hc:∀ j,∑ i,‖B i j‖≤C):
    ∑ i,‖B.mulVec v i‖^2≤C^2*∑ j,‖v j‖^2:=by
  let K (i j:I):ℂ→L[ℝ]ℂ:=scalarRealCLM (B i j)
  have hrow(i:I):∑ j,‖K i j‖≤C:=
    (Finset.sum_le_sum (fun j _=>scalarRealCLM_norm (B i j))).trans (hr i)
  have hcol(j:I):∑ i,‖K i j‖≤C:=
    (Finset.sum_le_sum (fun i _=>scalarRealCLM_norm (B i j))).trans (hc j)
  simpa [K,scalarRealCLM_apply,Matrix.mulVec,dotProduct] using block_schur_energy K v C hC hrow hcol

theorem weighted_matrix_schur_energy (B:Matrix I I ℂ) (w:I→I→ℝ) (hw:∀ i j,1≤w i j)
    (v:I→ℂ) (C:ℝ) (hC:0≤C)
    (hr:∀ i,∑ j,w i j*‖B i j‖≤C) (hc:∀ j,∑ i,w i j*‖B i j‖≤C):
    ∑ i,‖B.mulVec v i‖^2≤C^2*∑ j,‖v j‖^2:=by
  apply matrix_schur_energy B v C hC
  · intro i
    exact (Finset.sum_le_sum (fun j _=>by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hw i j) (norm_nonneg (B i j)))).trans (hr i)
  · intro j
    exact (Finset.sum_le_sum (fun i _=>by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hw i j) (norm_nonneg (B i j)))).trans (hc j)

end
end XuGap.ActualNativeSignSchur
#print axioms XuGap.ActualNativeSignSchur.scalarRealCLM_apply
#print axioms XuGap.ActualNativeSignSchur.scalarRealCLM_norm
#print axioms XuGap.ActualNativeSignSchur.matrix_schur_energy
#print axioms XuGap.ActualNativeSignSchur.weighted_matrix_schur_energy
