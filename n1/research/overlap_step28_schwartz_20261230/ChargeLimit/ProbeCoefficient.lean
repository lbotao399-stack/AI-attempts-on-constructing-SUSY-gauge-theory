import ChargeLimit.ProbeUniform

/-! A quantitative secant estimate down to the true second derivative at fixed coupling and period. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Laplace.Probe

open scoped ContDiff

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord Face faces)
open Chart (Box field slot link)
open Tree (Mat Vec)
open FreeHessian (shifted readL)
variable {N : ℕ+} {β r R s C K D κ : ℝ} {c : SU2 → ℝ} {X W : Chart.Field N}
  {V : GaugeField N} {Y : Links (Free N)} {p : Face N}
open Gibbs (m m_pos distSq dist_nonneg)
variable {H : Force.Collar c}
variable {J : Constants H} {t u : ℝ} {Z : Chart.Field N} {U : GaugeField N}
open Chart (Bounds encode)
open Chart.Bounds.Modulus (budget budget_pos opt_bound)
open Chart.Coordinates (total_small data classical Control)
open ComplexLink (length_nonneg length_sq length_norm length_scale)
open Fluctuation (center rateShift shift)
variable {A : Tree.Links N} {L : Bounds c} {M : ℝ}


lemma nearby (A : Tree.Links N) (hr : 0 < r) :
    ∀ᶠ u : ℝ in 𝓝[≠] 0, |u| * extent A < r := by
  have h : Continuous (fun u : ℝ => |u| * extent A) :=
    continuous_id.abs.mul continuous_const
  exact (h.continuousAt.continuousWithinAt (x:=0) (s:={(0:ℝ)}ᶜ)).eventually
    (gt_mem_nhds (by simpa using hr))

theorem coefficient (hc : IsCutoff c) :
    ∃ a r K : ℝ, 0 < a ∧ 0 < r ∧ 0 < K ∧
    ∀ᶠ β in atTop, ∀ {N : ℕ+}, (m N:ℝ) ≤ β * a →
    ∀ (A : Tree.Links N) (t : ℝ), t ≠ 0 → |t| * extent A < r →
    |rateShift β c (Tree.lift A) t - shift β c (Tree.lift A) A| ≤
      K * extent A ^3 * |t| := by
  obtain ⟨a,r,K,ha,hr,hK,h⟩ := uniform hc
  refine ⟨a,r,K,ha,hr,hK,?_⟩
  filter_upwards [eventually_gt_atTop 0,h] with β hb hh
  intro N hN A t ht hx
  have hu := Fluctuation.fixed_shift hc (Thermal.Model.lifted A) (Tree.lifted A) hb
  have hv : Tendsto (fun u => K * extent A ^3 * (|t|+|u|)) (𝓝[≠] (0:ℝ))
      (𝓝 (K * extent A ^3 * |t|)) := by
    simpa only [Pi.mul_def,abs_zero,add_zero] using
      ((continuous_const.mul (continuous_const.add continuous_id.abs) :
        Continuous (fun u : ℝ => K * extent A ^3 * (|t|+|u|))).continuousWithinAt
          (x:=0) (s:={(0:ℝ)}ᶜ) |>.tendsto)
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hu).abs hv ?_
  filter_upwards [eventually_mem_nhdsWithin,nearby A hr] with u h0 hy
  exact hh hN A t u ht h0 hx hy

end ChargeLimit.Laplace.Probe
