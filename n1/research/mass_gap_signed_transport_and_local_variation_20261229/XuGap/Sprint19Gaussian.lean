import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp

/-!
# Physical finite Gaussian on the union of active coordinates

The inverse below is the inverse of the marginal covariance block, before
division by the common real inverse coupling. The normalizer is constructed
from Lebesgue measure. Completing the square gives every projected MGF.
-/

noncomputable section
namespace XuGap.Sprint19
open MeasureTheory Real Matrix ProbabilityTheory
open scoped Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

structure Chart (I : Type*) [Fintype I] [DecidableEq I] where
  C : Matrix I I ℝ
  Q : Matrix I I ℝ
  m : I → ℝ
  symm : Cᵀ = C
  qsymm : Qᵀ = Q
  left : Q * C = 1
  right : C * Q = 1
  lower : ∃ b : ℝ, 0 < b ∧ ∀ v : I → ℝ, b * (v ⬝ᵥ v) ≤ v ⬝ᵥ Q *ᵥ v

namespace Chart
variable (A : Chart I) {a : ℝ}

def weight (a : ℝ) (x : I → ℝ) : ℝ :=
  exp (-(a / 2) * ((x - A.m) ⬝ᵥ A.Q *ᵥ (x - A.m)))

def mass (a : ℝ) : ℝ := ∫ x, A.weight a x

def pdf (a : ℝ) (x : I → ℝ) : ℝ := A.weight a x / A.mass a

def law (a : ℝ) : Measure (I → ℝ) :=
  volume.withDensity (fun x => ENNReal.ofReal (A.pdf a x))

theorem continuous_weight (a : ℝ) : Continuous (A.weight a) := by
  unfold weight mulVec dotProduct
  simp only [Pi.sub_apply]
  fun_prop

theorem weight_integrable (ha : 0 < a) : Integrable (A.weight a) := by
  obtain ⟨b, hb, h⟩ := A.lower
  have hs := Integrable.fintype_prod (ι := I)
    (f := fun _ (t : ℝ) => exp (-(a / 2 * b) * t ^ 2))
    (fun _ => integrable_exp_neg_mul_sq (by positivity : 0 < a / 2 * b))
  refine (hs.comp_sub_right A.m).mono' (A.continuous_weight a).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x => ?_
  unfold weight
  rw [Real.norm_of_nonneg (exp_pos _).le, ← Real.exp_sum, ← Finset.mul_sum]
  apply Real.exp_le_exp.mpr
  have he := mul_le_mul_of_nonneg_left (h (x - A.m)) (show 0 ≤ a / 2 by positivity)
  simp only [dotProduct, ← sq] at he ⊢
  linarith only [he]

theorem mass_pos (ha : 0 < a) : 0 < A.mass a :=
  integral_pos_of_integrable_nonneg_nonzero (x := A.m) (A.continuous_weight a)
    (A.weight_integrable ha) (fun _ => (exp_pos _).le) (exp_pos _).ne'

theorem pdf_pos (ha : 0 < a) (x : I → ℝ) : 0 < A.pdf a x :=
  div_pos (exp_pos _) (A.mass_pos ha)

theorem continuous_pdf (a : ℝ) : Continuous (A.pdf a) := (A.continuous_weight a).div_const _

theorem pdf_integrable (ha : 0 < a) : Integrable (A.pdf a) :=
  (A.weight_integrable ha).div_const _

theorem pdf_normalized (ha : 0 < a) : (∫ x, A.pdf a x) = 1 := by
  unfold pdf
  rw [integral_div]
  exact div_self (A.mass_pos ha).ne'

theorem law_integral (ha : 0 < a) (f : (I → ℝ) → ℝ) :
    (∫ x, f x ∂A.law a) = ∫ x, A.pdf a x * f x := by
  unfold law
  rw [integral_withDensity_eq_integral_toReal_smul
    (A.continuous_pdf a).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (A.pdf_pos ha _).le, smul_eq_mul]

theorem law_integrable (ha : 0 < a) (f : (I → ℝ) → ℝ) :
    Integrable f (A.law a) ↔ Integrable (fun x => A.pdf a x * f x) := by
  unfold law
  rw [integrable_withDensity_iff_integrable_smul'
    (A.continuous_pdf a).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (A.pdf_pos ha _).le, smul_eq_mul]

theorem shift_form (v w : I → ℝ) (s : ℝ) :
    (w - s • (A.C *ᵥ v)) ⬝ᵥ A.Q *ᵥ (w - s • (A.C *ᵥ v)) =
      w ⬝ᵥ A.Q *ᵥ w - 2 * s * (v ⬝ᵥ w) + s ^ 2 * (v ⬝ᵥ A.C *ᵥ v) := by
  have e : (A.C *ᵥ v) ⬝ᵥ A.Q *ᵥ w = v ⬝ᵥ w := by
    rw [dotProduct_mulVec, ← mulVec_transpose, A.qsymm, mulVec_mulVec, A.left, one_mulVec]
  rw [mulVec_sub, mulVec_smul, mulVec_mulVec, A.left, one_mulVec,
    sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct,
    dotProduct_sub, e, dotProduct_smul, dotProduct_comm w v, dotProduct_comm (A.C *ᵥ v) v]
  simp only [smul_eq_mul]
  ring

theorem tilt (ha : 0 < a) (v c x : I → ℝ) (t : ℝ) :
    A.pdf a x * exp (t * (v ⬝ᵥ (x - c))) =
    exp (t * (v ⬝ᵥ (A.m - c)) + t ^ 2 * ((v ⬝ᵥ A.C *ᵥ v) / a) / 2) *
      A.pdf a (x - (t / a) • (A.C *ᵥ v)) := by
  unfold pdf weight
  rw [div_mul_eq_mul_div, ← mul_div_assoc, ← exp_add, ← exp_add,
    sub_right_comm x _ A.m, A.shift_form, show v ⬝ᵥ (x - c) =
      v ⬝ᵥ (x - A.m) + v ⬝ᵥ (A.m - c) by rw [← dotProduct_add, sub_add_sub_cancel]]
  congr 2
  field_simp
  ring

theorem projected_mgf (ha : 0 < a) (v c : I → ℝ) (t : ℝ) :
    mgf (fun x => v ⬝ᵥ (x - c)) (A.law a) t =
      exp (t * (v ⬝ᵥ (A.m - c)) + t ^ 2 * ((v ⬝ᵥ A.C *ᵥ v) / a) / 2) := by
  unfold mgf
  rw [A.law_integral ha]
  simp_rw [A.tilt ha v c _ t]
  rw [integral_const_mul, integral_sub_right_eq_self, A.pdf_normalized ha, mul_one]

theorem projected_domain (ha : 0 < a) (v c : I → ℝ) :
    0 ∈ interior (integrableExpSet (fun x => v ⬝ᵥ (x - c)) (A.law a)) := by
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset Filter.univ_mem
  intro t _
  change Integrable (fun x => exp (t * (v ⬝ᵥ (x - c)))) (A.law a)
  rw [A.law_integrable ha]
  simp_rw [A.tilt ha v c _ t]
  exact ((A.pdf_integrable ha).comp_sub_right _).const_mul _

end Chart

theorem projected_second {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hdom : 0 ∈ interior (integrableExpSet X μ)) (u w : ℝ)
    (h : ∀ t : ℝ, mgf X μ t = exp (t * u + t ^ 2 * w / 2)) :
    (∫ x, X x ^ 2 ∂μ) = w + u ^ 2 := by
  have e (t : ℝ) : HasDerivAt (mgf X μ) (exp (t * u + t ^ 2 * w / 2) * (u + t * w)) t := by
    rw [funext h]
    apply HasDerivAt.exp
    convert ((hasDerivAt_id' t).mul_const u).add
      ((((hasDerivAt_id' t).pow 2).mul_const w).div_const 2) using 1
    ring
  have d : deriv (mgf X μ) = fun t => mgf X μ t * (u + t * w) := by
    funext t
    rw [(e t).deriv, h]
  have e2 := (e 0).mul (((hasDerivAt_id' (0 : ℝ)).mul_const w).const_add u)
  have e3 := (hasDerivAt_iteratedDeriv_mgf hdom 1)
  rw [iteratedDeriv_one, d] at e3
  have r := e3.unique e2
  simp only [zero_mul, exp_zero, mul_one, one_mul, h, zero_pow (by decide : 2 ≠ 0),
    zero_div, add_zero] at r
  rw [r]
  ring

end XuGap.Sprint19

#print axioms XuGap.Sprint19.Chart.continuous_weight
#print axioms XuGap.Sprint19.Chart.weight_integrable
#print axioms XuGap.Sprint19.Chart.mass_pos
#print axioms XuGap.Sprint19.Chart.pdf_pos
#print axioms XuGap.Sprint19.Chart.continuous_pdf
#print axioms XuGap.Sprint19.Chart.pdf_integrable
#print axioms XuGap.Sprint19.Chart.pdf_normalized
#print axioms XuGap.Sprint19.Chart.law_integral
#print axioms XuGap.Sprint19.Chart.law_integrable
#print axioms XuGap.Sprint19.Chart.shift_form
#print axioms XuGap.Sprint19.Chart.tilt
#print axioms XuGap.Sprint19.Chart.projected_mgf
#print axioms XuGap.Sprint19.Chart.projected_domain
#print axioms XuGap.Sprint19.projected_second
