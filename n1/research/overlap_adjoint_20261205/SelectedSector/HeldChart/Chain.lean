import HeldChart.Volume

/-! At a protected pair the two right translations compose to the same centered chart. Taking determinants gives the oriented Jacobian identity. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix NormedSpace Filter Topology
open scoped Matrix Matrix.Norms.Operator ContDiff

theorem chain {x : Fin 3 → ℝ} {V : SU2} (h : regular (link x * V)) :
    translation (link (translation V x))⁻¹ ∘ translation V =ᶠ[𝓝 x]
      translation (link x)⁻¹ := by
  filter_upwards [held_near h] with y hy
  rw [Function.comp_apply]
  change logarithm (fundamental (link (translation V y) * (link (translation V x))⁻¹)) = _
  rw [hy,(held_near h).self_of_nhds,_root_.mul_inv_rev, _root_.mul_assoc, mul_inv_cancel_left]
  rfl

theorem volume_chain {x : Fin 3 → ℝ} {V : SU2} (h : regular (link x * V)) :
    volumeFactor (translation V x) * (fderiv ℝ (translation V) x).det =
      volumeFactor x := by
  have diff (W : SU2) := (translate W).differentiable (by simp)
  have e := (chain h).fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x (diff _ _) (diff _ _)] at e
  unfold volumeFactor
  rw [← e]
  exact (LinearMap.det_comp _ _).symm

theorem extend_aux (f : (Fin 3 → ℝ) → ℝ) (d : ContDiff ℝ ∞ f) (e : f 0 = 1) :
    ∃ j : (Fin 3 → ℝ) → ℝ, ContDiff ℝ ∞ j ∧
      (∀ x, 1/2 < j x) ∧ (∀ᶠ x in 𝓝 0, j x = f x) := by
  have h : ∀ᶠ x in 𝓝 0, 1/2 < f x :=
    d.continuous.continuousAt.eventually (lt_mem_nhds (by rw [e]; norm_num))
  obtain ⟨ρ,dρ,eρ,hρ⟩ := inside h
  exact ⟨f ∘ ρ,d.comp dρ,hρ,eρ.mono fun _ hx => congrArg f hx⟩

theorem positive_extension :
    ∃ j : (Fin 3 → ℝ) → ℝ, ContDiff ℝ ∞ j ∧
      (∀ x, 1/2 < j x) ∧ (∀ᶠ x in 𝓝 0, j x = volumeFactor x) :=
  extend_aux volumeFactor smooth_volume origin_volume

def jac := positive_extension.choose

theorem jac_smooth : ContDiff ℝ ∞ jac := positive_extension.choose_spec.1

theorem jac_lower (x : Fin 3 → ℝ) : 1/2 < jac x := positive_extension.choose_spec.2.1 x

theorem jac_positive (x : Fin 3 → ℝ) : 0 < jac x := lt_trans (by norm_num) (jac_lower x)

theorem jac_agrees : ∀ᶠ x in 𝓝 0, jac x = volumeFactor x := positive_extension.choose_spec.2.2

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.chain
#print axioms XuGap.HeldChart.volume_chain
#print axioms XuGap.HeldChart.extend_aux
#print axioms XuGap.HeldChart.positive_extension
#print axioms XuGap.HeldChart.jac
#print axioms XuGap.HeldChart.jac_smooth
#print axioms XuGap.HeldChart.jac_lower
#print axioms XuGap.HeldChart.jac_positive
#print axioms XuGap.HeldChart.jac_agrees
