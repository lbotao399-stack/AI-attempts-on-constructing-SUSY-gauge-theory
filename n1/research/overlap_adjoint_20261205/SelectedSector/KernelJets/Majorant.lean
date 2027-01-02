import KernelJets.Decay

/-! Integrability of the common dominating function against the original normalized density. The half-precision integral is used only in this proof. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open GroupedPaths MagneticGrid Matrix Filter Topology MeasureTheory
open scoped ENNReal ContDiff
variable {γ ι κ χ : Type} [Fintype γ] [Fintype ι] [DecidableEq ι]
    [Fintype χ] {chart : Set (ι → ℝ)}
    {β : ℂ} {Kc Dc a R S : ℝ} {k : ℕ} {e : κ × χ ↪ ι}
    {Q C : Matrix ι ι ℝ} {d : γ → ι → ℝ} {x : γ → ℝ}
    {ratio : γ → (ι → ℝ) → ℂ} {mark : (ι → ℝ) → ℂ}
    (data : GaussianData Q C β Kc Dc a R S k e d x ratio mark chart)

def major (Q : Matrix ι ι ℝ) (β : ℂ) (Kc : ℝ) (d : γ → ι → ℝ) (x : γ → ℝ)
    (N : ℕ) (z : ι → ℝ) : ℝ :=
  ‖originalJoinedDensity944 Q β z‖ * (∏ g, ratioPrice d x g z) *
    (energy z^N * Real.exp (1/(16*Kc)*energy z))

theorem density_measured (Q : Matrix ι ι ℝ) (β : ℂ) :
    Measurable (originalJoinedDensity944 Q β) := by
  unfold originalJoinedDensity944
  have h := originalRealQuadraticMeas944 Q
  fun_prop

include data in
theorem major_nn (N : ℕ) (z : ι → ℝ) : 0 ≤ major Q β Kc d x N z := by
  have h : 0 ≤ ∏ g, ratioPrice d x g z :=
    Finset.prod_nonneg fun i _ => mul_nonneg (data.price i) (Real.exp_nonneg _)
  have e := energy_pos z
  unfold major
  positivity

include data in
theorem major_integrable (N : ℕ) : Integrable (major Q β Kc d x N) := by
  have q := originalGaussianIntegrable944 _ (originalPositiveCovarianceScale944 data.positive
    (half_pos data.realPart))
  have m : Measurable (major Q β Kc d x N) := by
    have h := density_measured Q β
    unfold major ratioPrice energy
    fun_prop
  apply (q.const_mul (‖originalComplexPartition944 Q β‖⁻¹ * (∏ g, x g) *
    ((N.factorial:ℝ)/(2/(16*Kc)-1/(16*Kc))^N) * Real.exp (2*(∑ g, x g)+2/(16*Kc)))).mono'
    m.aestronglyMeasurable
  exact Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs,abs_of_nonneg (major_nn data N z)]
    exact compare data N z

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.major
#print axioms XuGap.KernelJets.density_measured
#print axioms XuGap.KernelJets.major_nn
#print axioms XuGap.KernelJets.major_integrable
