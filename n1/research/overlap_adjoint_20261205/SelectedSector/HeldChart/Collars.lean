import HeldChart.Integrable

/-! Choose an inner ball on which the inverse change stays inside the fixed chart for every nearby copy. The radius is independent of the lattice and the mean. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix NormedSpace Filter Topology
open scoped Matrix Matrix.Norms.Operator ContDiff
open MeasureTheory Set
open scoped ENNReal

theorem neighborhood :
    ∀ᶠ p : (Fin 3 → ℝ) × SU2 in 𝓝 (0,1),
      translation p.2 p.1 ∈ interior window ∧
      translation p.2⁻¹ (translation p.2 p.1) = p.1 := by
  have t : Continuous (fun p : (Fin 3 → ℝ) × SU2 => translation p.2 p.1) :=
    smooth_log.continuous.comp (continuous_input.comp
      ((continuous_link.comp continuous_fst).mul continuous_snd))
  have e : Tendsto (fun p : (Fin 3 → ℝ) × SU2 => translation p.2 p.1) (𝓝 (0,1)) (𝓝 0) := by
    have e₀ : logarithm (fundamental 1) = 0 := log_one
    simpa only [translation,link_zero,one_mul,e₀] using t.tendsto ((0:Fin 3 → ℝ),(1:SU2))
  filter_upwards [e (interior_mem_nhds.mpr window_nhds),joint_protection] with p ok good
  refine ⟨ok,?_⟩
  exact (show logarithm (fundamental (link (translation p.2 p.1) * p.2⁻¹)) = p.1 by
    rw [(held_near good.2.1).self_of_nhds,mul_inv_cancel_right,good.1])

theorem collar_exists :
    ∃ r : ℝ, 0 < r ∧ ∃ Q ∈ 𝓝 (1 : SU2),
      ∀ y : Fin 3 → ℝ, ‖y‖ ≤ r → ∀ V ∈ Q, translation V y ∈ interior window ∧
        translation V⁻¹ (translation V y) = y := by
  obtain ⟨p,hp,Q,hQ,e⟩ := mem_nhds_prod_iff.mp neighborhood
  obtain ⟨r,hr,b⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hp
  exact ⟨r,hr,Q,hQ,fun y hy V hV =>
    e (a := (y,V)) ⟨b (by simpa using hy),hV⟩⟩

def radius := collar_exists.choose

theorem radius_pos : 0 < radius := collar_exists.choose_spec.1

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.neighborhood
#print axioms XuGap.HeldChart.collar_exists
#print axioms XuGap.HeldChart.radius
#print axioms XuGap.HeldChart.radius_pos
