import ChargeLimit.Bulk.Jacobian

/-! Dilation by a factor in [1/2,1] costs at most eight per link, regardless of the period. -/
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

lemma angular_integrable (hg : Continuous g) (r : ℝ) :
    IntegrableOn g (closedBall 0 r) volume :=
  hg.continuousOn.integrableOn_compact (isCompact_closedBall _ _)

lemma angular_scale (g : Space E → ℝ) (r : ℝ) (hs : 0 < s) :
    (∫ u in closedBall 0 r, g (s • u)) =
      (s^dim E)⁻¹ * ∫ u in closedBall 0 (s*r), g u := by
  rw [← integral_indicator measurableSet_closedBall,
    ← integral_indicator (s:=closedBall _ (s*r)) measurableSet_closedBall]
  have he : (closedBall (0:Space E) r).indicator (fun u => g (s • u)) =
      fun u => (closedBall 0 (s*r)).indicator g (s • u) := by
    funext u
    simp only [Set.indicator,mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,
      abs_of_pos hs,mul_le_mul_iff_right₀ hs]
  rw [he,Measure.integral_comp_smul_of_nonneg _ _ _ (hR:=hs.le),smul_eq_mul]
  rfl

lemma angular_bound (hg : Continuous g) (hp : ∀ u, 0 ≤ g u) (hr : 0 ≤ r) (ha : r ≤ a)
    (hs : 1/2 ≤ s) (hu : s ≤ 1) :
    (∫ u in closedBall 0 r, g (s • u)) ≤ 8^Fintype.card E * ∫ u in closedBall 0 a, g u := by
  have hh : 0 < s := by linarith
  have hn : s⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hh).mpr (by linarith)
  rw [angular_scale g r hh,← inv_pow,Asymptotic.dimension]
  refine mul_le_mul ?_ ?_ (integral_nonneg fun u => hp _) (by positivity)
  · exact (pow_le_pow_left₀ (inv_nonneg.mpr hh.le) hn _).trans_eq
      (by rw [mul_comm,pow_mul]; norm_num)
  exact setIntegral_mono_set (angular_integrable hg _)
    (Eventually.of_forall hp)
    (Eventually.of_forall (closedBall_subset_closedBall
      ((mul_le_of_le_one_left hr hu).trans ha)))

end ChargeLimit.Bulk
