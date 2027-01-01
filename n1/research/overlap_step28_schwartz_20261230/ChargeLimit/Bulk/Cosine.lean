import ChargeLimit.Bulk.Grid

/-! Lower the chart Jacobian by a product of identical strictly positive one-link factors. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Haar (Links law Edge)
open LocalHaar (Space put cosines)
open Asymptotic (dim)
variable {E : Type} [Fintype E] {N : ℕ+} {t a d b r s J K H : ℝ}
  {f : Links E → ℝ} {u : Space E} {g : Space E → ℝ} {x : Links E} {W : LocalHaar.Window}

lemma cos_pos : 0 < Real.cos 1 := Real.cos_pos_of_le_one (by simp)

lemma cosine_bound (hu : ‖u‖ ≤ 1) : Real.cos 1 ^ Fintype.card E ≤ cosines u := by
  rw [cosines,← Finset.card_univ,← Finset.prod_const]
  apply Finset.prod_le_prod (fun _ _ => cos_pos.le)
  intro e _
  have he : |u e 1| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (u e) _).trans ((norm_le_pi_norm u e).trans hu)
  have hh := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_gt_three]) he
  rw [Real.cos_abs] at hh
  exact hh.trans (le_abs_self _)

lemma jacobian (h : LocalFormula W E J) (hc : Continuous f) (hp : ∀ x, 0 ≤ f x)
    (hs : ∀ x, f x ≠ 0 → dist x 1 ≤ W.d) :
    J * (Real.cos 1 ^ Fintype.card E *
      ∫ u in closedBall (0:Space E) W.a, f (put u)) ≤ ∫ x, f x ∂law E := by
  rw [h.2 _ hc hs,← integral_const_mul]
  have he : Continuous (fun u => f (put u)) := hc.comp (LocalHaar.put_cont E)
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on
    (angular_integrable (continuous_const.mul he) _)
    (angular_integrable ((LocalHaar.cosines_cont E).mul he) _) measurableSet_closedBall ?_) h.1.le
  intro u hu
  exact mul_le_mul_of_nonneg_right
    (cosine_bound ((mem_closedBall_zero_iff.mp hu).trans W.small)) (hp _)

def chartFactor (W : LocalHaar.Window) := Gibbs.mass (W.d/2) * Real.cos 1 / 8

lemma chartFactor_pos (W : LocalHaar.Window) : 0 < chartFactor W :=
  div_pos (mul_pos (Gibbs.mass_pos (half_pos W.core)) cos_pos) (by norm_num)

end ChargeLimit.Bulk
