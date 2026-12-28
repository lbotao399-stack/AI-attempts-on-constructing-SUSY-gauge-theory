import D4Bridge.ShearAverage

/-! Recover the infinitesimal generator by translating the averaging interval. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {E : Type} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hc : Continuous f) (hz : f 0 = 1) (hp : ∀ x y, f (x+y) = f x * f y)

include hc hz hp in
theorem orbit_differentiable : Differentiable ℝ f := by
  obtain ⟨d,u,r⟩ := unit_average hc hz
  let G := fun x : ℝ => ∫ t in (0:ℝ)..x, f t
  have g : Differentiable ℝ G := fun x => (average_slope hc x).differentiableAt
  have eq : f = fun x => (d⁻¹ • (G (x+d) - G x)) * (↑u⁻¹ : E) := by
    funext x
    dsimp [G]
    rw [← orbit_integral hc hp,← mul_smul_comm,← r,mul_assoc,Units.mul_inv,mul_one]
  rw [eq]
  exact (((g.comp (differentiable_id.add_const d)).sub g).const_smul d⁻¹).mul_const _

include hc hz hp in
theorem orbit_derivative (x : ℝ) : HasDerivAt f (f x * deriv f 0) x := by
  have d := (orbit_differentiable hc hz hp 0).hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope_zero]
  convert (d.tendsto_slope_zero.const_mul (f x)) using 1
  funext t
  simp only [zero_add, hz,hp x,mul_sub,mul_one,mul_smul_comm]

#print axioms XuGap.NativeSchwartz.orbit_differentiable
#print axioms XuGap.NativeSchwartz.orbit_derivative
end XuGap.NativeSchwartz
