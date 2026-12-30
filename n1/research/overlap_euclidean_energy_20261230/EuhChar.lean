import EuhIntegral
import ChVBorel
import ChVHeat

/-!
# The real boundary and positive imaginary axis of the scalar spectral integral
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open ChiralValues
open EuclideanEnergy Complex
namespace EuclideanHeat
variable {T : Theory}

variable (B : T.U.BorelCalculus)

theorem real_boundary (v : T.H) {z : ℂ} (h : z.im = 0) :
    (∫ p, wave z p ∂B.μ v) = ⟪v,T.U.trans (z.re • axis) v⟫_ℂ := by
  rw [characteristic B v]
  apply integral_congr_ae
  filter_upwards [show ∀ᵐ p ∂B.μ v, p ∈ forwardCone from B.support v] with p hp
  have e : z = (↑z.re : ℂ) := by apply Complex.ext <;> simp [h]
  simp only [wave,character,max_eq_left hp.1,axis,EuclideanSpace.single_apply,
    PiLp.smul_apply,smul_eq_mul]
  simp
  congr 1
  conv => lhs; lhs; rw [e]
  ring

theorem imaginary (v : T.H) {t : ℝ} (h : 0 ≤ t) :
    (∫ p, wave (↑t * I) p ∂B.μ v) = ⟪v,B.read (heat t) v⟫_ℂ := by
  rw [B.measure _ (heat_bdd h)]
  apply integral_congr_ae
  filter_upwards with p
  simp only [wave,heat,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg]
  congr 1
  rw [← mul_assoc, mul_assoc (↑t : ℂ), I_mul_I]
  ring

theorem wave_bound (μ : Measure E4) [IsFiniteMeasure μ] {z : ℂ} (h : 0 ≤ z.im) :
    ‖∫ p, wave z p ∂μ‖ ≤ ∫ _ : E4, (1 : ℝ) ∂μ := by
  exact norm_integral_le_of_norm_le (integrable_const _) (Eventually.of_forall (wave_le h))

#print axioms EuclideanHeat.real_boundary
#print axioms EuclideanHeat.imaginary
#print axioms EuclideanHeat.wave_bound
end EuclideanHeat
