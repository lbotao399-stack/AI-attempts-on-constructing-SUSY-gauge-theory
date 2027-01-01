import ChargeLimit.GHIntegral
import ChargeLimit.GHIdent

/-! Dominated convergence for the entire unsubtracted constant-link response, with the total stencil cancellation made before passage to the limit. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.Holonomy

open Matrix
open Annulus (axis index boxes)
open Infrared (z)
open Screening (mesh mesh_pos)
open FiniteDet (momentum slot)
variable {N : ℕ+} {i j a b n : Fin 4} {c : Root} {r h t s l μ : ℝ} {u v w : Space}
open MeshLimit (sample strip strip_compact strip_safe)
variable {x y : Space} {C δ m R : ℝ} {p : Base}
open FiniteScreen (period_pos real_top mesh_limit eventually_four)
open FiniteDet (corner)
open Screening (quad Sites)
open RealWave (energy uniform waves)

lemma majorant (hm : 0 < m) (i : Fin 4) :
    ∃ B : Space → ℝ, Integrable B ∧
      ∀ᶠ N : ℕ+ in atTop, ∀ x, ‖grid N i m x‖ ≤ B x := by
  obtain ⟨C,hc,ht⟩ := tail hm i
  obtain ⟨K,hk,hs⟩ := finite_bound hm i (max 32 m)
  let A := (closedBall (0:Space) (max 32 m)).indicator (fun _ => K)
  have hi : Integrable A :=
    (integrableOn_const (isCompact_closedBall (0:Space) _).measure_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  refine ⟨fun x => A x + C * major x,hi.add (major_int.const_mul C),?_⟩
  filter_upwards [hs] with N hn
  intro x
  have ha : 0 ≤ A x := Set.indicator_nonneg (fun _ _ => hk) _
  have hb := mul_nonneg hc (major_nn x)
  rw [Real.norm_eq_abs,grid]
  by_cases hx : x ∈ boxes N
  · rw [Set.indicator_of_mem hx]
    rcases le_total ‖x‖ (max 32 m) with hr|hr
    · apply le_add_of_le_of_nonneg _ hb
      rw [show A x = K from Set.indicator_of_mem (mem_closedBall_zero_iff.mpr hr) _]
      exact hn x hr
    exact le_add_of_nonneg_of_le ha (ht N x hx hr)
  rw [Set.indicator_of_notMem hx,abs_zero]
  exact add_nonneg ha hb

theorem absolute (hm : 0 < m) (i : Fin 4) : Integrable (limit i m) := by
  obtain ⟨B,hi,h⟩ := majorant hm i
  refine hi.mono' ?_ ?_
  · exact aestronglyMeasurable_of_tendsto_ae atTop (f:=fun N : ℕ+ => grid N i m)
      (fun N => (grid_int N i m).aestronglyMeasurable)
      (Eventually.of_forall (pointwise hm i))
  exact Eventually.of_forall fun x => le_of_tendsto (pointwise hm i x).norm
    (h.mono fun _ hN => hN x)

theorem constant_limit (hm : 0 < m) (i : Fin 4) :
    Tendsto (fun N : ℕ+ => mesh N^2 * uniform N i (mesh N*m)) atTop
      (𝓝 (∫ x, limit i m x)) := by
  obtain ⟨B,hi,h⟩ := majorant hm i
  have ht := tendsto_integral_filter_of_dominated_convergence B
    (Eventually.of_forall fun N => (grid_int N i m).aestronglyMeasurable)
    (h.mono fun _ hN => Eventually.of_forall hN) hi (Eventually.of_forall (pointwise hm i))
  refine ht.congr fun N => ?_
  rw [subtracted N i hm.ne',grid_sum]

end ChargeLimit.VectorLoop.Holonomy
