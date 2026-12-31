import Guarded.Radial
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! A fixed profile on one vector block vanishes together with all derivatives outside its compact outer ball, independently of the number of Gaussian positions. -/
namespace XuGap.InteriorJets
noncomputable section
open scoped BigOperators

open Guarded Filter Topology
open scoped ContDiff
variable {χ : Type} [Fintype χ] {a b : ℝ} (h : a^2 < b^2)

def fixed (a b : ℝ) (v : χ → ℝ) :=
  radial (Equiv.punitProd χ).toEmbedding a b PUnit.unit v

theorem fixed_smooth : ContDiff ℝ ∞ (fixed a b : (χ → ℝ) → ℝ) :=
  radial_smooth _ _

include h in
theorem fixed_zero {v : χ → ℝ} (outside : |b| < ‖v‖) : fixed a b v = 0 := by
  apply radial_zero _ _ _ h
  obtain ⟨i,hi⟩ := not_forall.mp (mt (pi_norm_le_iff_of_nonneg (x := v) (abs_nonneg b)).mpr
    outside.not_ge)
  rw [Real.norm_eq_abs] at hi
  change b^2 ≤ ∑ j, (v j)^2
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => (v j)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  rw [← sq_abs b,← sq_abs (v i)]
  exact pow_le_pow_left₀ (abs_nonneg _) (le_of_not_ge hi) _

include h in
theorem outside_ball (k : ℕ) {v : χ → ℝ} (outside : |b| < ‖v‖) :
    iteratedFDeriv ℝ k (fixed a b) v = 0 := by
  have e : fixed a b =ᶠ[𝓝 v] (fun _ => 0) := by
    filter_upwards [continuousAt_const.eventually_lt continuous_norm.continuousAt outside] with u hu
    exact fixed_zero h hu
  rw [(e.iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_fun_zero]
  rfl

end
end XuGap.InteriorJets
#print axioms XuGap.InteriorJets.fixed
#print axioms XuGap.InteriorJets.fixed_smooth
#print axioms XuGap.InteriorJets.fixed_zero
#print axioms XuGap.InteriorJets.outside_ball
