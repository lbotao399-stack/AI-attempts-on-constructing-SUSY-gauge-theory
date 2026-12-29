import D4Bridge.OptimalBudget

/-! A signed common test can lose mass before normalization. The cost scales quadratically under rescaling, including at zeros of either endpoint. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {F G : Y → ℝ}

/-- The test can change sign, and the cost need not be strictly positive. -/
def sharedProbe (μ : Measure Y) (F G : Y → ℝ) (a K : ℝ) : Prop :=
  ∃ u c : Y → ℝ, Integrable u μ ∧ Integrable c μ ∧
    a ≤ (∫ y, u y ∂μ) ∧ (∫ y, c y ∂μ) ≤ K ∧
    (∀ᵐ y ∂μ, 0 ≤ c y ∧ u y^2 ≤ F y*c y ∧ u y^2 ≤ G y*c y)

theorem rescale_probe {a K r T : ℝ} (hr : 0 < r) (har : r ≤ a) (hk : K ≤ T)
    (p : sharedProbe μ F G a K) : endpointBudget μ F G (r^2 / T)⁻¹ := by
  obtain ⟨u,c,fu,fc,t,z,b⟩ := p
  refine ⟨fun y => r⁻¹ * u y,fun y => (r⁻¹)^2 * c y,
    fu.const_mul _,fc.const_mul _,?_,?_,?_⟩
  · rw [integral_const_mul,← div_eq_inv_mul]
    exact (one_le_div hr).mpr (har.trans t)
  · rw [integral_const_mul,inv_div,inv_pow,← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (z.trans hk) (sq_nonneg _)
  filter_upwards [b] with y hy
  rw [mul_pow,mul_left_comm (F y),mul_left_comm (G y)]
  exact ⟨mul_nonneg (sq_nonneg _) hy.1,mul_le_mul_of_nonneg_left hy.2.1 (sq_nonneg _),
    mul_le_mul_of_nonneg_left hy.2.2 (sq_nonneg _)⟩

theorem shared_probe_bound (f : Integrable F μ) (g : Integrable G μ)
    (hF : ∀ᵐ y ∂μ, 0 ≤ F y) (hG : ∀ᵐ y ∂μ, 0 ≤ G y)
    {a K r T : ℝ} (hr : 0 < r) (hT : 0 < T) (har : r ≤ a) (hk : K ≤ T)
    (p : sharedProbe μ F G a K) : r^2 / T ≤ sharedIntegral μ F G :=
  (budget_iff f g hF hG (div_pos (pow_pos hr _) hT)).mp (rescale_probe hr har hk p)

#print axioms XuGap.NativeSchwartz.sharedProbe
#print axioms XuGap.NativeSchwartz.rescale_probe
#print axioms XuGap.NativeSchwartz.shared_probe_bound
end XuGap.NativeSchwartz
