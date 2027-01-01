import ChargeLimit.FSHigh
import ChargeLimit.FSHighBound

/-! Dominated convergence of the full physical correction and absolute convergence of its limiting integral. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FiniteScreen

open Annulus (axis index cell boxes lead)
open Screening (mesh mesh_pos)
open Propagator (label momentum)
open VectorLoop (unitDir)
open Infrared (curve rad ratio omega)
variable {i j : Fin 4} {r s t h C D : ℝ} {x y u v : Space}
variable {N : ℕ+} {k : Lattice N}

theorem high_limit (i j : Fin 4) :
    Tendsto (fun N : ℕ+ => ∫ x, high N i j x) atTop (𝓝 (∫ x, boundPart i j x)) := by
  obtain ⟨C,hC,h⟩ := high_bound i j
  refine tendsto_integral_filter_of_dominated_convergence (major C) ?_ ?_
    (major_int hC) (high_ae i j)
  · filter_upwards [eventually_four] with N n using (high_int n i j).aestronglyMeasurable
  filter_upwards [eventually_four] with N n
  filter_upwards [VectorLoop.ae_pos] with x hx using h n hx

theorem boundPart_int (i j : Fin 4) : Integrable (boundPart i j) := by
  obtain ⟨C,hC,h⟩ := high_bound i j
  refine (major_int hC).mono' ?_ ?_
  · refine aestronglyMeasurable_of_tendsto_ae atTop (f:=fun N : ℕ+ =>
      VectorLoop.scaled N.val (pack N i j))
      (fun N => (VectorLoop.scaled_int (pack_int _ _ _) (period_pos N)).aestronglyMeasurable) ?_
    filter_upwards [high_ae i j] with x hx
    refine hx.congr' ?_
    filter_upwards [eventually_four] with N n
    rw [high_eq n]
  filter_upwards [VectorLoop.ae_pos,high_ae i j] with x hx ht
  refine le_of_tendsto ht.norm ?_
  filter_upwards [eventually_four] with N n using h n hx

end ChargeLimit.FiniteScreen
