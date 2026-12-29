import ResidualLaw.SeaIntegral
import ResidualLaw.SeaSharp
import XuGap.SignedWeights
import XuGap.IntegralRadical

/-! One positive probability relative to the original link measure.
The weight and the full signed line use the very same mass. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix BigOperators ComplexConjugate
namespace XuGap
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied
set_option maxHeartbeats 3600000
set_option maxRecDepth 5900
variable (r : ActualU1FiniteRegulator)
local notation "Z" => denominator (n:=r.geometry.n) r.beta
local notation "μ" => linkMeasure r.geometry.n
variable {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)

def sea_weight (t : ℝ) (U : r.gaugeConfig) : ℝ := massWeight r t U / (Z t).re

theorem sea_weight_integrable (t : ℝ) : Integrable (sea_weight r t) μ :=
  (mass_integrable r t).div_const _

include hm hm1 in
theorem sea_weight_nonnegative (U : r.gaugeConfig) : 0 ≤ sea_weight r m U := by
  obtain ⟨p,q⟩ := sea_lower r hm.le hm1
  exact div_nonneg (nonnegative_mass_weight r m hm U) (p.le.trans q)

theorem sea_weight_zero (t : ℝ) (U : r.gaugeConfig)
    (h : gaugeDensity r.beta U = 0) : sea_weight r t U = 0 := by
  simp [sea_weight,massWeight,h]

include hm hm1 in
theorem sea_probability : (∫ U, sea_weight r m U ∂μ) = 1 := by
  obtain ⟨p,q⟩ := sea_lower r hm.le hm1
  have e : (∫ U, massWeight r m U ∂μ) = (Z m).re := by
    rw [mass_denominator r m,Complex.ofReal_re]
  unfold sea_weight
  rw [integral_div,e,div_self (p.trans_le q).ne']

def sea_pair_weight (t : ℝ) (l : r.gaugeConfig → Line r.geometry.n)
    (U : r.gaugeConfig) : ℝ :=
  sea_weight r t U * (t * rowPower ((l U).row ᵥ* sea_K U t))

include hm hm1 in
theorem sea_pair_nonnegative (l : r.gaugeConfig → Line r.geometry.n) (U : r.gaugeConfig) :
    0 ≤ sea_pair_weight r m l U :=
  mul_nonneg (sea_weight_nonnegative r hm hm1 U) (mul_nonneg hm.le (rowPower_nn _))

include hm hm1 in
theorem sea_pair_physical (l : r.gaugeConfig → Line r.geometry.n) (U : r.gaugeConfig) :
    (((1-m) * sea_pair_weight r m l U : ℝ):ℂ) =
      (gaugeDensity r.beta U : ℂ) * fieldKet U m ((l U).put 1) / Z m := by
  by_cases h : gaugeDensity r.beta U = 0
  · simp [sea_pair_weight,sea_weight_zero r m U h,h]
  have e : ((Z m).re : ℂ) = Z m := Complex.ext rfl (sea_real r m).symm
  rw [Line.put_apply,centered_anti charge_transpose (partner (l U).row),
    neg_smul,smul_neg,neg_neg,map_smul,smul_eq_mul,sea_line_measured r.beta U h hm hm1,
    sea_pair_weight,sea_weight,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_div,
    e,mass_cast,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_mul]
  ring

include hm hm1 in
theorem sea_geometric (l : r.gaugeConfig → Line r.geometry.n) (U : r.gaugeConfig) :
    Real.sqrt (sea_weight r m U * (sea_pair_weight r m l U / m)) =
      sea_weight r m U * rowLength ((l U).row ᵥ* sea_K U m) := by
  have e : sea_pair_weight r m l U / m =
      sea_weight r m U * rowPower ((l U).row ᵥ* sea_K U m) := by
    rw [sea_pair_weight,mul_left_comm,mul_div_cancel_left₀ _ hm.ne']
  rw [e,← mul_assoc,← pow_two,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (sea_weight_nonnegative r hm hm1 U)]
  rfl

#print axioms XuGap.sea_weight
#print axioms XuGap.sea_weight_integrable
#print axioms XuGap.sea_weight_nonnegative
#print axioms XuGap.sea_weight_zero
#print axioms XuGap.sea_probability
#print axioms XuGap.sea_pair_weight
#print axioms XuGap.sea_pair_nonnegative
#print axioms XuGap.sea_pair_physical
#print axioms XuGap.sea_geometric
end XuGap
