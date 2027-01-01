import ChargeLimit.GMEdgeBound
import ChargeLimit.GMCenter

/-! The full sum-minus-integral difference in mesh units tends to the integral of a single absolutely integrable correction. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.MeshLimit

open Annulus (axis index cell boxes)
open Screening (mesh mesh_pos)
open FiniteDet (momentum corner)
variable {i j : Fin 4} {r s t l h g μ L C D δ : ℝ} {x y u v w : Space}
  {p : Base} {N : ℕ+} {k : Lattice N}
open FiniteScreen (center period_pos real_top mesh_limit eventually_four)
variable {m R : ℝ}
open FiniteScreen (openCube closedCube cube_ae open_eventually outside_eventually)

theorem excess_limit (hm : 0 < m) (i j : Fin 4) :
    Tendsto (fun N => ∫ x, excess N i j m x) atTop (𝓝 0) := by
  obtain ⟨R,D,h⟩ := far hm i j
  have hi : Integrable (zone.indicator (fun _ => 256*D)) :=
    (integrableOn_const zone_compact.measure_lt_top.ne).integrable_indicator zone_meas
  have ht : Tendsto (fun N : ℕ+ => ∫ x, scaled N.val (excess N i j m) x)
      atTop (𝓝 (∫ _ : Space, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun N =>
        (scaled_int (excess_int N i j hm) (period_pos N)).aestronglyMeasurable)
      ?_ hi (excess_ae i j m)
    filter_upwards [eventually_four,real_top.eventually (eventually_ge_atTop (4*R))] with N n hn
    change 4*R ≤ (N.val:ℝ) at hn
    exact Eventually.of_forall (h.bound n (by linarith))
  simp only [scaled_integral (period_pos _),integral_zero] at ht
  exact ht

theorem discrepancy (hm : 0 < m) (i j : Fin 4) :
    Tendsto (fun N => (∫ x, gridPart N i j m x) - (∫ x, cubePart N i j m x)) atTop
      (𝓝 (∫ x, remainder i j m x)) := by
  have he := (excess_limit hm i j).add (low_converges hm i j)
  rw [zero_add] at he
  refine he.congr fun N => ?_
  rw [show (∫ x, excess N i j m x) =
        (∫ x, gridPart N i j m x) - (∫ x, cubePart N i j m x) - (∫ x, low N i j m x) by
      unfold excess
      rw [integral_sub ((grid_int _ _ _ _).sub' (cube_int _ _ _ hm)) (low_int _ _ _ hm),
        integral_sub (grid_int _ _ _ _) (cube_int _ _ _ hm)],sub_add_cancel]

end ChargeLimit.VectorLoop.MeshLimit
