import LocalBounds.Reciprocal

/-!
# One support radius and one kernel cost for the two tests

The constants are fixed before both the physical energy and the
dimensionless width. The original root factor is kept.
-/
noncomputable section
open MeasureTheory Set Topology Filter
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
set_option maxHeartbeats 620000

variable {v : ℂ} {I : Finset UniformGradient.Chart} {e ρ : ℝ}

theorem probe_radius (hv : v ≠ 0) (p : Probe I) :
    ∃ K : ℝ, 0 < K ∧ ∀ e ρ : ℝ, 0 < e → 0 < ρ → ∀ k,
      (inverseAt hv p ρ e).f k ≠ 0 ∨ (innerTest hv p ρ e).f k ≠ 0 →
        ‖k‖ ≤ K*(e*ρ) := by
  obtain ⟨M,hm⟩ := p.test.compact.isBounded.exists_norm_le
  refine ⟨max 1 M, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro e ρ he hρ k h
  have hi : (inverseAt hv p ρ e).f k ≠ 0 := by
    rcases h with h|h
    · exact h
    intro h₀
    exact h (by rw [inner_formula hv p hρ he,h₀,zero_mul,mul_zero])
  have h₁ : k ∈ tsupport (inverseAt hv p ρ e).f :=
    subset_closure (s := Function.support (inverseAt hv p ρ e).f) hi
  have h₂ := (undo_spec hv p.unit.le (atScale p.test e ρ)).support h₁
  have h₃ : k ∈ tsupport (atScale p.test e ρ).f :=
    tsupport_mul_subset_left (g := fun q : Momentum => multiplier ((2:ℝ) • q)) h₂
  have h₄ := hm _ (rescaled_support p.test e ρ h₃)
  rw [ratio_eq he hρ,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_eq_div] at h₄
  exact (div_le_iff₀ (mul_pos he hρ)).mp (h₄.trans (le_max_right _ _))

theorem probe_price (hv : v ≠ 0) (p : Probe I) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ e ρ : ℝ,
      kernelNorm (inverseAt hv p ρ e) ≤ L ∧ kernelNorm (innerTest hv p ρ e) ≤ L := by
  let X := kernelNorm p.test * kernelNorm (rootMultiplier hv p.w)
  let Y := kernelNorm (reciprocalProfile p) * kernelNorm (rootMultiplier hv p.w)
  exact ⟨max 0 (max X Y),le_max_left _ _,fun e ρ =>
    ⟨(Compose.inverse_cost hv p e ρ).trans ((le_max_left X Y).trans (le_max_right _ _)),
    (inner_cost hv p ρ e).trans ((le_max_right X Y).trans (le_max_right _ _))⟩⟩

#print axioms XuGap.EnergyUnits.probe_radius
#print axioms XuGap.EnergyUnits.probe_price
end EnergyUnits
end XuGap
