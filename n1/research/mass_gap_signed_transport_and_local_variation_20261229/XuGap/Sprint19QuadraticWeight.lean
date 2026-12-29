import XuGap.Sprint19History
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# A sufficient exponential envelope for native second moments

The quadratic weight uses each chart's own displacement and precision.
The dimension cost is explicit. No ratios between the two densities are
assumed square integrable.
-/

noncomputable section
namespace XuGap.Sprint19
open Matrix MeasureTheory Real
open scoped Matrix

variable {I Ω E : Type*} [Fintype I] [DecidableEq I]
  [MeasurableSpace Ω] [NormedAddCommGroup E]

namespace Chart
variable (A : Chart I) {a b : ℝ}

def energy (x : I → ℝ) : ℝ := (x - A.m) ⬝ᵥ A.Q *ᵥ (x - A.m)

theorem centered_mass (a : ℝ) :
    A.mass a = ∫ x : I → ℝ, exp (-(a / 2) * (x ⬝ᵥ A.Q *ᵥ x)) :=
  integral_sub_right_eq_self (fun x => exp (-(a / 2) * (x ⬝ᵥ A.Q *ᵥ x))) A.m

theorem dilation (ha : 0 < a) (hb : 0 < b) :
    A.mass b = (√(a / b)) ^ Fintype.card I * A.mass a := by
  let R := √(a / b)
  have hr : 0 < R := Real.sqrt_pos.mpr (div_pos ha hb)
  have hr2 : a * R⁻¹ ^ 2 = b := by
    unfold R
    rw [inv_pow, Real.sq_sqrt (div_pos ha hb).le, inv_div, mul_div_cancel₀ _ ha.ne']
  let f := fun x : I → ℝ => exp (-(a / 2) * (x ⬝ᵥ A.Q *ᵥ x))
  have e (x : I → ℝ) : f (R⁻¹ • x) = exp (-(b / 2) * (x ⬝ᵥ A.Q *ᵥ x)) := by
    unfold f
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    congr 1
    linarith only [congrArg (· * (x ⬝ᵥ A.Q *ᵥ x)) hr2]
  rw [A.centered_mass b, A.centered_mass a]
  have c := Measure.integral_comp_inv_smul_of_nonneg volume f hr.le
  simp_rw [e] at c
  rw [Module.finrank_pi, smul_eq_mul] at c
  exact c

theorem square_tilt (ha : 0 < a) (hb : 0 < b) (M : ℝ) (x : I → ℝ) :
    A.pdf a x * (M * exp ((a - b) / 4 * A.energy x)) ^ 2 =
      (M ^ 2 * (√(a / b)) ^ Fintype.card I) * A.pdf b x := by
  have h := A.mass_pos ha
  have hr := Real.sqrt_pos.mpr (div_pos ha hb)
  have e : A.weight a x * exp ((a - b) / 4 * A.energy x) ^ 2 = A.weight b x := by
    rw [sq, ← Real.exp_add]
    unfold weight energy
    rw [← Real.exp_add]
    congr 1
    ring
  unfold pdf
  rw [A.dilation ha hb, ← e, mul_pow M]
  field_simp
  ring

end Chart

namespace History
variable {H : History I Ω} {A : Chart I} {a b M : ℝ} {F : Ω → E}

/-- For growth exp(α a energy), take b = (1 - 4α)a. The norm and the
envelope apply to the complete signed sum after its cancellations. -/
theorem finite_of_growth (ha : 0 < a) (hb : 0 < b)
    (hm : AEStronglyMeasurable F H.base)
    (h : ∀ᵐ z ∂H.base, ‖F z‖ ≤ M * exp ((a - b) / 4 * A.energy (H.coord z))) :
    H.FiniteRead A a F ∧ H.second A a F ≤ M ^ 2 * (√(a / b)) ^ Fintype.card I := by
  let J := M ^ 2 * (√(a / b)) ^ Fintype.card I
  have hi : Integrable (H.density A a) H.base := (H.pull (A.pdf_integrable ha)).1
  have hj : Integrable (H.density A b) H.base := (H.pull (A.pdf_integrable hb)).1
  have he : ∀ᵐ z ∂H.base, H.density A a z * ‖F z‖ ^ 2 ≤ J * H.density A b z := by
    filter_upwards [h] with z hz
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2)
      (H.positive A ha z).le).trans_eq (A.square_tilt ha hb M _)
  have hint : Integrable (fun z => H.density A a z * ‖F z‖ ^ 2) H.base := by
    refine (hj.const_mul J).mono' (hi.aestronglyMeasurable.mul (hm.norm.pow 2)) ?_
    filter_upwards [he] with z hz
    rwa [Real.norm_of_nonneg (mul_nonneg (H.positive A ha z).le (sq_nonneg _))]
  refine ⟨⟨hm, hint⟩, (integral_mono_ae hint (hj.const_mul J) he).trans_eq ?_⟩
  rw [integral_const_mul, H.normalized A hb, mul_one]

end History
end XuGap.Sprint19

#print axioms XuGap.Sprint19.Chart.centered_mass
#print axioms XuGap.Sprint19.Chart.dilation
#print axioms XuGap.Sprint19.Chart.square_tilt
#print axioms XuGap.Sprint19.History.finite_of_growth
