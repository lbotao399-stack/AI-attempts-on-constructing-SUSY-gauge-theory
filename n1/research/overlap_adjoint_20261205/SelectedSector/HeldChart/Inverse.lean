import HeldChart.North
import HeldChart.Collar

/-! Use the genuine inverse on a neighborhood of zero. The auxiliary extension outside it is smooth to every order. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix NormedSpace Filter Topology
open scoped Matrix Matrix.Norms.Operator ContDiff

theorem analytic_coordinates : ContDiff ℝ ω coordinates := by
  have h : ContDiff ℝ ω (exp : Mat2 → Mat2) :=
    contDiff_iff_contDiffAt.mpr fun x => (exp_analytic (𝕂 := ℝ) x).contDiffAt
  exact vector.contDiff.comp (h.comp lie.contDiff)

theorem inverse_exists :
    ∃ f : (Fin 3 → ℝ) → (Fin 3 → ℝ), ContDiff ℝ ∞ f ∧
      (∀ᶠ x in 𝓝 0, f (coordinates x) = x) ∧
      (∀ᶠ x in 𝓝 0, coordinates (f x) = x) := by
  have d := analytic_coordinates.contDiffAt (x := 0)
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let g := d.localInverse tangent hn
  have diff : ContDiffAt ℝ ω g 0 := by
    have z : ContDiffAt ℝ ω g (coordinates 0) := d.to_localInverse tangent hn
    rwa [origin] at z
  obtain ⟨ρ, smooth, small, cap⟩ := inside (diff.eventually (by simp))
  refine ⟨g ∘ ρ,contDiff_iff_contDiffAt.mpr fun x =>
    ((cap x).of_le le_top).comp x smooth.contDiffAt,?_,?_⟩
  · have t : Tendsto coordinates (𝓝 0) (𝓝 0) := by
      simpa only [origin] using smooth_coordinates.continuous.tendsto 0
    have l : ∀ᶠ x in 𝓝 0, g (coordinates x) = x :=
      (d.hasStrictFDerivAt' tangent hn).eventually_left_inverse
    filter_upwards [t.eventually small,l] with x hx h
    exact (congrArg g hx).trans h
  · have r : ∀ᶠ x in 𝓝 (coordinates 0), coordinates (g x) = x :=
      (d.hasStrictFDerivAt' tangent hn).eventually_right_inverse
    rw [origin] at r
    filter_upwards [small,r] with x hx h
    simp only [Function.comp_apply,hx,h]

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.analytic_coordinates
#print axioms XuGap.HeldChart.inverse_exists
