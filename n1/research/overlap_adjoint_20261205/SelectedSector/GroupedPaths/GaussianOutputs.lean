import GroupedPaths.SelectedGaussian

/-! The same Gaussian factor pays the sum of the absolute integrals of all signed coefficients, integrability of each coefficient and the norm of the integrated exterior polynomial. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open MeasureTheory Matrix
open scoped ENNReal
variable {γ ι κ χ Out : Type} [Fintype γ] [Fintype ι] [DecidableEq ι] [Fintype κ]
    [Fintype χ] [Fintype Out] {chart : Set (ι → ℝ)}
    {β : ℂ} {K D a R S : ℝ} {k : ℕ} {e : κ × χ ↪ ι}
    {Q C : Matrix ι ι ℝ} {d : γ → ι → ℝ} {x : γ → ℝ}
    {ratio : γ → (ι → ℝ) → ℂ} {score : (ι → ℝ) → ℂ}
variable (data : GaussianData Q C β K D a R S k e d x ratio score chart)
    (f : Out → (ι → ℝ) → ℂ) {B : ℝ}

include data in
theorem GaussianData.integrate
    (hB : 0 ≤ B) (hf : ∀ y, Measurable (f y))
    (off : ∀ z, z ∉ chart → allOutputs f z = 0)
    (onChart : ∀ z ∈ chart, ‖allOutputs f z‖ ≤ B*(∏ g, ratioPrice d x g z)*scorePrice S k z) :
    let ρ := MagneticGrid.originalJoinedDensity944 Q β
    let L := integralPrice β K D a R S k e x B
    (∑ y, ∫⁻ z, ENNReal.ofReal ‖ρ z * f y z‖) ≤ L ∧
    (∀ y, Integrable (fun z => ρ z * f y z)) ∧
    ENNReal.ofReal (∑ y, ‖∫ z, ρ z * f y z‖) ≤ L := by
  intro ρ L
  have hρ : Measurable ρ := by
    unfold ρ MagneticGrid.originalJoinedDensity944
    have h := originalRealQuadraticMeas944 Q
    fun_prop
  have hF (g : γ) (z : ι → ℝ) : 0 ≤ ratioPrice d x g z :=
    mul_nonneg (data.price g) (Real.exp_pos _).le
  have hm (g : γ) : Measurable (ratioPrice d x g) := by
    unfold ratioPrice
    fun_prop
  have hs : Measurable (scorePrice (ι := ι) S k) := by
    unfold scorePrice
    fun_prop
  have sp (z : ι → ℝ) :
      0 ≤ scorePrice S k z ∧ scorePrice S k z ≤ S*(1+∑ i, (z i)^2)^k :=
    ⟨mul_nonneg data.coeff (by positivity), le_rfl⟩
  refine output_integrable f hf ρ hρ integralPrice_finite ?_
  apply originalSelectedSignedComponentBound851 Q C data.positive β data.realPart
    (R := R) data.pos data.inverse data.cap data.tail data.tilt e d x (ratioPrice d x)
    data.nn data.price data.rows data.small hF hm (fun _ _ => le_rfl)
    k (scorePrice S k) (fun _ => B) data.coeff hs sp hB (fun _ => ⟨hB,le_rfl⟩)
    (allOutputs f) (allOutputs_measurable f hf)
  intro z
  by_cases h : z ∈ chart
  · rw [Set.indicator_of_mem (show z ∈ {z : ι → ℝ | ∀ j : κ, R^2 ≤
      ∑ i : χ, (z (e (j,i)))^2} from data.event z h), mul_one]
    exact ENNReal.ofReal_le_ofReal (onChart z h)
  · rw [off z h, norm_zero, ENNReal.ofReal_zero]
    exact bot_le

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.GaussianData.integrate
