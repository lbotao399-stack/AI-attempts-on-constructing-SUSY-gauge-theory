import ChargeLimit.Jump
import ChargeLimit.Laplace

/-! One-dimensional uniqueness for an integrable density. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace ChargeLimit.Spectrum

lemma collapse {g : ℝ → ℂ} (hc : Continuous g) {C : ℝ} (hb : ∀ x, ‖g x‖ ≤ C)
    (x : ℝ) :
    Tendsto (fun ε : ℝ => ∫ u : ℝ, ((1+u^2)⁻¹ : ℝ) • g (x+ε*u))
      (𝓝[>] 0) (𝓝 (Real.pi • g x)) := by
  have ht : (∫ u : ℝ, ((1+u^2)⁻¹ : ℝ) • g x) = Real.pi • g x := by
    rw [integral_smul_const,integral_univ_inv_one_add_sq]
  rw [← ht]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u => (1+u^2)⁻¹ * C) ?_ ?_ (integrable_inv_one_add_sq.mul_const C) ?_
  · exact Eventually.of_forall fun ε => Continuous.aestronglyMeasurable
      ((show Continuous (fun u : ℝ => (1+u^2)⁻¹) by
        exact (continuous_const.add (continuous_id.pow 2)).inv₀ (fun u => by dsimp; positivity)).smul
          (hc.comp (by fun_prop)))
  · exact Eventually.of_forall fun ε => Eventually.of_forall fun u => by
      rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (1+u^2)⁻¹)]
      exact mul_le_mul_of_nonneg_left (hb _) (by positivity)
  · refine Eventually.of_forall fun u => ?_
    have h₁ : Tendsto (fun ε : ℝ => x+ε*u) (𝓝[>] 0) (𝓝 x) := by
      have h₀ : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x:=x)).add (h₀.mul_const u)
    exact tendsto_const_nhds.smul (hc.continuousAt.tendsto.comp h₁)

theorem uniqueness {g : ℝ → ℂ} (hc : Continuous g) (hi : Integrable g)
    {C : ℝ} (hb : ∀ x, ‖g x‖ ≤ C) (h : orthogonal g)
    {x : ℝ} (hx : ∀ᶠ t in 𝓝 x, g t = 0) (y : ℝ) : g y = 0 := by
  have hl := lower hc hi h
  have hu := cauchy_across hc hi hx hl
  have hz : ∀ z : ℂ, z.im ≠ 0 → cauchy g z = 0 :=
    fun z hz => hz.lt_or_gt.elim (hl z) (hu z)
  have he : Real.pi • g y = 0 :=
    tendsto_nhds_unique (collapse hc hb y)
      (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono
        (fun _ hε => (jump_zero hc hi hz y hε).symm)))
  exact (smul_eq_zero.mp he).resolve_left Real.pi_ne_zero

end ChargeLimit.Spectrum
