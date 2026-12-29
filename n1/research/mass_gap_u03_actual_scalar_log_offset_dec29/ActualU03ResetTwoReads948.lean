import Mathlib

/-! Original reset §§2–3: after the wave and constant terms, the
short affine-Hessian read and the long gauge test are paid on one
regular array. The latter is supported at cover number m_L, and so
has zero short read. A scalar atom has no fermion-word read. -/
noncomputable section
namespace XuGap.ActualU03ResetTwoReads948
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def shortResidual (H : V →ₗ[ℝ] ℝ) (L E : V) : V := E - H E • L

def longShift (G : V →ₗ[ℝ] ℝ) (S E₁ : V) : ℝ := -G E₁ / G S

def resetResidual (H G : V →ₗ[ℝ] ℝ) (L S E : V) : V :=
  shortResidual H L E + longShift G S (shortResidual H L E) • S

theorem short_read (H : V →ₗ[ℝ] ℝ) (L E : V) (hL : H L = 1) :
    H (shortResidual H L E) = 0 := by simp [shortResidual,hL]

theorem both_scalar_reads (H G : V →ₗ[ℝ] ℝ) (L S E : V)
    (hL : H L = 1) (hS : H S = 0) (hg : G S ≠ 0) :
    H (resetResidual H G L S E) = 0 ∧ G (resetResidual H G L S E) = 0 := by
  constructor
  · simp [resetResidual,short_read H L E hL,hS]
  · simp only [resetResidual,map_add,map_smul,smul_eq_mul,longShift,
               neg_div,neg_mul,div_mul_cancel₀ _ hg,add_neg_cancel]

theorem preserve_fermion_read (H G W : V →ₗ[ℝ] ℝ) (L S E : V)
    (hL : W L=0) (hS : W S=0) :
    W (resetResidual H G L S E) = W E := by simp [resetResidual,shortResidual,hL,hS]

/-- The two signs are the original positive-log convention.
The actual correction after support restoration is -dloc+dq times
the fixed unit classical action. -/
theorem coupling_sign (β m dloc dq : ℝ) :
    (β+m-dloc)+dq=β+m-(dloc-dq) := by ring

end XuGap.ActualU03ResetTwoReads948
end

#print axioms XuGap.ActualU03ResetTwoReads948.short_read
#print axioms XuGap.ActualU03ResetTwoReads948.both_scalar_reads
#print axioms XuGap.ActualU03ResetTwoReads948.preserve_fermion_read
#print axioms XuGap.ActualU03ResetTwoReads948.coupling_sign
