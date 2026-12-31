import WindowJets.Spectral
import WindowJets.Scale

/-! Rescale the shifted principal matrix by M/(M+v) inside the estimate. Undo this rescaling on the actual inverse. The Gaussian covariance itself is unchanged. -/
namespace XuGap.WindowJets
noncomputable section
open scoped BigOperators

open Matrix ActualPrincipalGramSpectral851 ActualPrincipalPathPower851
open ActualResolventExponential851 ActualPhysicalWindowResidual851 ActualSelectedCovarianceDerived851
open ActualPhysicalWindowDecay851 ActualRowColQuadratic851
variable {G I : Type} [Fintype G] [Fintype I] [DecidableEq G] [DecidableEq I]
    {d : G → G → ℝ} {ρ σ m M P Q B : ℝ} {A R : Matrix G G ℝ}

def factor (M v : ℝ) := M/(M+v)

variable {v : ℝ} (hM : 0 < M) (hv : 0 ≤ v)
include hM hv in
theorem factor_pos : 0 < factor M v := by unfold factor; positivity

include hM hv in
theorem factor_le : factor M v ≤ 1 := by
  rw [factor,div_le_iff₀ (by positivity),one_mul]
  exact le_add_of_nonneg_right hv

omit [Fintype G] [Fintype I] in
include hM hv in
theorem factor_diag (e : I ↪ G) (i j : I) :
    ‖factor M v * (v • (1 : Matrix I I ℝ)) i j‖ ≤
      (M • (1 : Matrix G G ℝ)) (e i) (e j) := by
  by_cases h : i = j
  · subst j
    simp only [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one,
      Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (factor_pos hM hv).le hv)]
    rw [factor,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith
  simp [h,e.injective.eq_iff]

omit [Fintype G] in
include hM in
theorem diag_nn (i j : G) : 0 ≤ (M • (1 : Matrix G G ℝ)) i j := by
  by_cases h : i = j <;> simp [h,hM.le]

include hM in
theorem diag_bound (g : Geometry d) : Bounds d ρ (M • (1 : Matrix G G ℝ)) M := by
  refine ⟨diag_nn hM,hM.le,?_,?_⟩
  · intro i
    rw [Finset.sum_eq_single i]
    · simp [g.diag]
    · intro j _ h
      simp [Ne.symm h]
    · simp
  intro j
  rw [Finset.sum_eq_single j]
  · simp [g.diag]
  · intro i _ h
    simp [h]
  · simp

include hM hv in
theorem undo (U : Matrix I I ℝ) (hU : U.PosDef) :
    factor M v • (factor M v • U)⁻¹ = U⁻¹ := by
  letI := invertibleOfNonzero (factor_pos hM hv).ne'
  rw [Matrix.inv_smul U _ (isUnit_iff_ne_zero.mpr hU.det_pos.ne'),
    smul_smul,mul_invOf_self,one_smul]

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.factor
#print axioms XuGap.WindowJets.factor_pos
#print axioms XuGap.WindowJets.factor_le
#print axioms XuGap.WindowJets.factor_diag
#print axioms XuGap.WindowJets.diag_nn
#print axioms XuGap.WindowJets.diag_bound
#print axioms XuGap.WindowJets.undo
