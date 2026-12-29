import D4Bridge.SharedBudget

/-! The least feasible quadratic cost is attained if the common mass is positive. Arbitrarily large one-end totals are allowed throughout. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {F G C : Y → ℝ}

theorem weight_budget (f : Integrable F μ) (g : Integrable G μ)
    (hF : ∀ᵐ y ∂μ, 0 ≤ F y) (hG : ∀ᵐ y ∂μ, 0 ≤ G y)
    {r : ℝ} (hr : 0 < r) (h : r ≤ sharedIntegral μ F G) :
    endpointBudget μ F G r⁻¹ := by
  let M := fun y => min (F y) (G y)
  have m : Integrable M μ := f.inf g
  let I := ∫ y, M y ∂μ
  change r ≤ I at h
  have i := hr.trans_le h
  refine ⟨fun y => I⁻¹ * M y,fun y => (I⁻¹)^2 * M y,
    m.const_mul _,m.const_mul _,?_,?_,?_⟩
  · rw [integral_const_mul]
    exact (inv_mul_cancel₀ i.ne').symm.le
  · rw [integral_const_mul]
    change (I⁻¹)^2 * I ≤ r⁻¹
    rw [sq, mul_assoc, inv_mul_cancel₀ i.ne', mul_one]
    simpa only [one_div] using one_div_le_one_div_of_le hr h
  filter_upwards [hF,hG] with y fy gy
  have my : 0 ≤ M y := le_min fy gy
  have t : 0 ≤ (I⁻¹)^2 * M y := mul_nonneg (sq_nonneg _) my
  have q : (I⁻¹ * M y)^2 = M y * ((I⁻¹)^2 * M y) := by ring
  exact ⟨t,q.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) t),
    q.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) t)⟩

theorem budget_iff (f : Integrable F μ) (g : Integrable G μ)
    (hF : ∀ᵐ y ∂μ, 0 ≤ F y) (hG : ∀ᵐ y ∂μ, 0 ≤ G y)
    {r : ℝ} (hr : 0 < r) :
    endpointBudget μ F G r⁻¹ ↔ r ≤ sharedIntegral μ F G := by
  refine ⟨fun p => ?_,weight_budget f g hF hG hr⟩
  have a := budget_weight f g hF hG (inv_pos.mpr hr) p
  rwa [← div_eq_inv_mul,(le_div_iff₀ hr),one_mul] at a

#print axioms XuGap.NativeSchwartz.weight_budget
#print axioms XuGap.NativeSchwartz.budget_iff
end XuGap.NativeSchwartz
