import SelectedSector.Bumps

/-! Evaluate the original ordered distribution at one separated
pair. Continuity is used only at that pair, before any radial limit. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

theorem pair_average {r : ℝ} (hr : 0 < r) (K : Momentum × Momentum → ℂ)
    (hm : AEStronglyMeasurable K (volume.prod volume)) (hc : ContinuousAt K 0) :
    Tendsto (fun k => ∫ z, density (narrow hr k) z • K z ∂volume.prod volume)
      atTop (𝓝 (K 0)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hc (ε/2) (half_pos hε)
  filter_upwards [(shortBump_limit (show 0 < r/8 by positivity)).eventually
    (gt_mem_nhds hδ)] with k hk
  let b := narrow hr k
  have hi : Integrable (density b) (volume.prod volume) :=
    b.integrable_normed.mul_prod b.integrable_normed
  have hb (z : Momentum × Momentum) :
      ‖density b z • (K z - K 0)‖ ≤ density b z * (ε/2) := by
    by_cases hz : density b z = 0
    · simp [hz]
    rw [norm_smul,Real.norm_of_nonneg (density_nonneg b z)]
    exact mul_le_mul_of_nonneg_left
      (by rw [← dist_eq_norm]; exact (hd ((density_ball b z hz).trans hk)).le)
      (density_nonneg b z)
  have he : Integrable (fun z => density b z • (K z - K 0)) (volume.prod volume) :=
    (hi.mul_const _).mono'
      (hi.aestronglyMeasurable.smul (hm.sub aestronglyMeasurable_const)) (Eventually.of_forall hb)
  have hI : Integrable (fun z => density b z • K z) (volume.prod volume) := by
    apply (he.add (hi.smul_const (K 0))).congr
    filter_upwards with z
    rw [Pi.add_apply,smul_sub,sub_add_cancel]
  have hdif : (∫ z, density b z • K z ∂volume.prod volume) - K 0 =
      ∫ z, density b z • (K z - K 0) ∂volume.prod volume := by
    simp_rw [smul_sub]
    rw [integral_sub hI (hi.smul_const _),integral_smul_const,density_mass,one_smul]
  change dist (∫ z, density b z • K z ∂volume.prod volume) (K 0) < ε
  rw [dist_eq_norm,hdif]
  apply lt_of_le_of_lt (norm_integral_le_of_norm_le (hi.mul_const _)
    (Eventually.of_forall hb))
  rw [integral_mul_const,density_mass,one_mul]
  exact half_lt_self hε

#print axioms XuGap.SelectedSector.pair_average
end XuGap.SelectedSector
