import WindowJets.Shift

/-! Uniform positive and exponential bounds for the scaled auxiliary resolvent. The principal restriction includes every crossing contribution. -/
namespace XuGap.WindowJets
noncomputable section
open scoped BigOperators

open Matrix ActualPrincipalGramSpectral851 ActualPrincipalPathPower851
open ActualResolventExponential851 ActualPhysicalWindowResidual851 ActualSelectedCovarianceDerived851
open ActualPhysicalWindowDecay851 ActualRowColQuadratic851
variable {G I : Type} [Fintype G] [Fintype I] [DecidableEq G] [DecidableEq I]
    {d : G → G → ℝ} {ρ σ m M P Q B : ℝ} {A R : Matrix G G ℝ}

variable (s : Spectral d ρ m M P)
    (lower : (A-m•(1 : Matrix G G ℝ)).PosSemidef)
    (upper : (M•(1 : Matrix G G ℝ)-A).PosSemidef)
    (row : ∀ i, ∑ j, weightAbs d ρ A i j ≤ P)
    (e : I ↪ G) {v : ℝ} (hv : 0 ≤ v)

def kernel (d : G → G → ℝ) (ρ m M P : ℝ) :=
  decay d (exponent ρ m M P) (M⁻¹*prefactor ρ m M P)

def mass (ρ m M P Q : ℝ) := (M⁻¹*prefactor ρ m M P)*Q

omit [Fintype G] [DecidableEq G] in
include s in
theorem kernel_nn (i j : G) : 0 ≤ kernel d ρ m M P i j :=
  mul_nonneg (mul_nonneg (inv_nonneg.mpr (s.gap.trans s.high).le) s.constants.2)
    (Real.exp_nonneg _)

omit [DecidableEq G] in
include s in
theorem kernel_bounds (hq : 0 ≤ Q)
    (sums : ∀ i, ∑ j, Real.exp (-(exponent ρ m M P-σ) * d i j) ≤ Q) :
    Bounds d σ (kernel d ρ m M P) (mass ρ m M P Q) :=
  decay_bounds s.geometry (mul_nonneg (inv_nonneg.mpr (s.gap.trans s.high).le)
    s.constants.2) hq sums

omit [Fintype I] [Fintype G] [DecidableEq G] in
include hv in
theorem shifted_positive (p : A.PosDef) :
    (actualWindow A e + v • (1 : Matrix I I ℝ)).PosDef :=
  (p.submatrix e.injective).add_posSemidef (Matrix.PosSemidef.one.smul hv)

include s lower upper row hv in
theorem scaled (i j : I) :
    ‖(factor M v • (actualWindow A e + v • (1 : Matrix I I ℝ)))⁻¹ i j‖ ≤
      kernel d ρ m M P (e i) (e j) := by
  have hM := s.gap.trans s.high
  have f := factor_pos hM hv
  have eq := undo hM hv _ (shifted_positive e hv (actualPositiveFromFloor A m s.gap lower))
  apply (mul_le_mul_iff_right₀ f).mp
  have b := spectral s lower upper row e hv i j
  rw [← eq,Matrix.smul_apply,norm_smul,Real.norm_eq_abs (factor M v),abs_of_pos f] at b
  refine b.trans_eq ?_
  unfold kernel decay factor
  field_simp

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.kernel
#print axioms XuGap.WindowJets.mass
#print axioms XuGap.WindowJets.kernel_nn
#print axioms XuGap.WindowJets.kernel_bounds
#print axioms XuGap.WindowJets.shifted_positive
#print axioms XuGap.WindowJets.scaled
