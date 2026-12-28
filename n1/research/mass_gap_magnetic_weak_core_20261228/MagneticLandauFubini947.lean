import Mathlib
namespace XuGap.MagneticLandauFubini947
noncomputable section
open MeasureTheory
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]

/-- A genuine slice-wise squared-energy estimate transfers to the product
measure, including a.e. slices and no pointwise exceptional-section claim. -/
theorem slice_floor_left
    (u v : X×Y→ℝ≥0∞) (hu : AEMeasurable u (μ.prod ν)) (hv : AEMeasurable v (μ.prod ν))
    (g : ℝ≥0∞) (hg : g ≠ ∞)
    (h : ∀ᵐ y ∂ν, g * (∫⁻ x, u (x,y) ∂μ) ≤ ∫⁻ x, v (x,y) ∂μ) :
    g * (∫⁻ z, u z ∂(μ.prod ν)) ≤ ∫⁻ z, v z ∂(μ.prod ν) := by
  rw [lintegral_prod_symm u hu,lintegral_prod_symm v hv,
    ←lintegral_const_mul' _ _ hg]
  exact lintegral_mono_ae h

omit [SFinite μ] in
theorem slice_floor_right
    (u v : X×Y→ℝ≥0∞) (hu : AEMeasurable u (μ.prod ν)) (hv : AEMeasurable v (μ.prod ν))
    (g : ℝ≥0∞) (hg : g ≠ ∞)
    (h : ∀ᵐ x ∂μ, g * (∫⁻ y, u (x,y) ∂ν) ≤ ∫⁻ y, v (x,y) ∂ν) :
    g * (∫⁻ z, u z ∂(μ.prod ν)) ≤ ∫⁻ z, v z ∂(μ.prod ν) := by
  rw [lintegral_prod u hu,lintegral_prod v hv,
    ←lintegral_const_mul' _ _ hg]
  exact lintegral_mono_ae h

/-- A rank-one ground state projection on each coordinate. No arbitrary
product of separate expectations is used: the kernel stays in the joint
integral against the same physical vector f. -/
def groundLeft (ψ : X→ℂ) (f : X×Y→ℂ) (z : X×Y) : ℂ :=
  ψ z.1 * ∫ x, star (ψ x) * f (x,z.2) ∂μ

def groundRight (χ : Y→ℂ) (f : X×Y→ℂ) (z : X×Y) : ℂ :=
  χ z.2 * ∫ y, star (χ y) * f (z.1,y) ∂ν

/-- Actual Fubini equality for the two rank-one physical kernels; the
joint weighted coefficient must be integrable. The finite-mode extension
uses a finite sum of exactly these identities. -/
theorem ground_projections_commute (ψ : X→ℂ) (χ : Y→ℂ) (f : X×Y→ℂ)
    (h : Integrable (fun z : X×Y => star (ψ z.1) * star (χ z.2) * f z) (μ.prod ν))
    (z : X×Y) :
    groundLeft μ ψ (groundRight ν χ f) z =
      groundRight ν χ (groundLeft μ ψ f) z := by
  unfold groundLeft groundRight
  let k : X×Y→ℂ := fun z => star (ψ z.1) * star (χ z.2) * f z
  have hl : (fun x => star (ψ x) * (χ z.2 * ∫ y, star (χ y)*f (x,y) ∂ν)) =
      fun x => χ z.2 * ∫ y, k (x,y) ∂ν := by
    funext x
    unfold k
    rw [←integral_const_mul]
    rw [←integral_const_mul,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with y
    ring
  have hr : (fun y => star (χ y) * (ψ z.1 * ∫ x, star (ψ x)*f (x,y) ∂μ)) =
      fun y => ψ z.1 * ∫ x, k (x,y) ∂μ := by
    funext y
    unfold k
    rw [←integral_const_mul]
    rw [←integral_const_mul,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    ring
  rw [hl,hr,integral_const_mul,integral_const_mul,
    ←integral_prod k h,←integral_prod_symm k h]
  ring


omit [SFinite μ] [SFinite ν] in
/-- In the physical finite magnetic fundamental rectangles the weighted
joint kernel is integrable for an L² input: the finite theta ground-state
columns are bounded measurable, and finite measure gives L²⊂L¹. -/
theorem ground_kernel_integrable [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (ψ : X→ℂ) (χ : Y→ℂ) (f : X×Y→ℂ)
    (hψ : Measurable ψ) (hχ : Measurable χ)
    (C D : ℝ) (hC : 0 ≤ C)
    (hbψ : ∀ x, ‖ψ x‖≤C) (hbχ : ∀ y, ‖χ y‖≤D)
    (hf : MemLp f 2 (μ.prod ν)) :
    Integrable (fun z : X×Y => star (ψ z.1) * star (χ z.2) * f z) (μ.prod ν) := by
  apply (hf.integrable (by norm_num)).bdd_mul
  · exact ((continuous_star.measurable.comp (hψ.comp measurable_fst)).mul (continuous_star.measurable.comp (hχ.comp measurable_snd))).aestronglyMeasurable
  · refine ⟨C*D,?_⟩
    intro z
    rw [norm_mul,norm_star,norm_star]
    exact mul_le_mul (hbψ z.1) (hbχ z.2) (norm_nonneg _) hC


end
end XuGap.MagneticLandauFubini947
#print axioms XuGap.MagneticLandauFubini947.slice_floor_left
#print axioms XuGap.MagneticLandauFubini947.slice_floor_right
#print axioms XuGap.MagneticLandauFubini947.ground_projections_commute

#print axioms XuGap.MagneticLandauFubini947.ground_kernel_integrable
