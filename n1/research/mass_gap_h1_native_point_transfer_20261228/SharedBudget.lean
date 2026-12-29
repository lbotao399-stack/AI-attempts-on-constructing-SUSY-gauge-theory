import D4Bridge.MinorityCost

/-! A signed test and a common quadratic cost suffice. They need not be supported by the vacuum measure. The two pointwise inequalities are checked against separate endpoint densities. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    {F G C : Y → ℝ}

/-- The two inequalities use the same test and the same underlying configuration. -/
def endpointBudget (μ : Measure Y) (F G : Y → ℝ) (K : ℝ) : Prop :=
  ∃ u c : Y → ℝ, Integrable u μ ∧ Integrable c μ ∧
    1 ≤ (∫ y, u y ∂μ) ∧ (∫ y, c y ∂μ) ≤ K ∧
    (∀ᵐ y ∂μ, 0 ≤ c y ∧ u y^2 ≤ F y*c y ∧ u y^2 ≤ G y*c y)

theorem signed_square {u x c k : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (h : u^2 ≤ x*c) :
    2*k*u ≤ k^2*x + c := by
  rcases hx.eq_or_lt with r|r
  · rw [← r,zero_mul] at h
    have t : u = 0 := by nlinarith
    simp [t,← r,hc]
  apply le_of_mul_le_mul_left _ r
  nlinarith only [h,sq_nonneg (k*x-u)]

theorem budget_weight (f : Integrable F μ) (g : Integrable G μ)
    (hF : ∀ᵐ y ∂μ, 0 ≤ F y) (hG : ∀ᵐ y ∂μ, 0 ≤ G y)
    {K : ℝ} (hK : 0 < K) (p : endpointBudget μ F G K) :
    1 ≤ K * sharedIntegral μ F G := by
  obtain ⟨u,c,fu,fc,t,z,b⟩ := p
  have m : Integrable (fun y => min (F y) (G y)) μ := f.inf g
  have a : (∫ y, 2*K*u y ∂μ) ≤ ∫ y, K^2 * min (F y) (G y) + c y ∂μ := by
    refine integral_mono_ae (fu.const_mul _) ((m.const_mul _).add fc) ?_
    filter_upwards [b,hF,hG] with y hy fy gy
    change 2*K*u y ≤ K^2 * min (F y) (G y) + c y
    rcases le_total (F y) (G y) with l|l
    · rw [min_eq_left l]
      exact signed_square hy.1 fy hy.2.1
    rw [min_eq_right l]
    exact signed_square hy.1 gy hy.2.2
  have hm : Integrable (fun y => K^2 * min (F y) (G y)) μ := m.const_mul _
  rw [integral_add hm fc, integral_const_mul, integral_const_mul] at a
  apply le_of_mul_le_mul_left _ hK
  unfold sharedIntegral
  nlinarith only [a,z,mul_le_mul_of_nonneg_left t hK.le]

#print axioms XuGap.NativeSchwartz.endpointBudget
#print axioms XuGap.NativeSchwartz.signed_square
#print axioms XuGap.NativeSchwartz.budget_weight
end XuGap.NativeSchwartz
