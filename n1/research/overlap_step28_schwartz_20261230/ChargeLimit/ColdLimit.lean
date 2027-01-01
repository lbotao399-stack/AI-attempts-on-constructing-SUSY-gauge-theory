import ChargeLimit.ColdBound

/-! The period may vary freely in the zero-temperature cost per free link. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Gibbs

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control weighted)
open Forest (linkSq)
variable {V : GaugeField N} {F G : Links (Free N)}

theorem classical_limit (hc : IsCutoff c)
    {ι : Type*} {l : Filter ι} {B : ι → ℝ} {n : ι → ℕ+}
    {U : (i : ι) → GaugeField (n i)}
    (hb : Tendsto B l atTop) (hu : Tendsto (fun i => linkSq chord (U i)) l (𝓝 0)) :
    Tendsto (fun i => (Laplace.rate (B i) c (U i) - Optimum.minimum (U i)) /
      (m (n i):ℝ)) l (𝓝 0) := by
  obtain ⟨ε,K,he,hk,h⟩ := classical_bound hc
  have hh : Tendsto (fun i => K / B i) l (𝓝 0) := tendsto_const_nhds.div_atTop hb
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hh
  filter_upwards [hb.eventually h,hu.eventually (gt_mem_nhds he)] with i hx hi
  rw [abs_div,abs_of_pos (m_pos (n i)),div_le_iff₀ (m_pos (n i))]
  exact (hx (U i) hi).2.trans (le_of_eq (by ring))

end ChargeLimit.Gibbs
