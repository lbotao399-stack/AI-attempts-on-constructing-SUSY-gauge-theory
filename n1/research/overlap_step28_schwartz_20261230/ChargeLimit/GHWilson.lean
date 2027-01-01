import ChargeLimit.GHDominated

/-! The unsubtracted real sine and cosine Wilson response including the full finite-size holonomy constant. -/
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
variable {α : Type} {L : Filter α} {P S : α → ℕ+} {a₀ : ℝ} {τ σ : α → ℝ}

def finite (i : Fin 4) (m : ℝ) := (∫ x, limit i m x) / Infrared.scale

def constant (i j : Fin 4) (m : ℝ) := MeshLimit.constant i j m + finite i m

def gauge (N : ℕ+) (i j : Fin 4) (m : ℝ) :=
  waves N i j (mesh N * m) / Screening.wilsonCost N

theorem finite_limit (hm : 0 < m) (i : Fin 4) :
    Tendsto (fun N : ℕ+ => uniform N i (mesh N*m) / Screening.wilsonCost N) atTop
      (𝓝 (finite i m)) := by
  have hc := FiniteScreen.cost_limit.const_mul Infrared.scale
  rw [mul_one] at hc
  refine ((constant_limit hm i).div hc Infrared.scale_pos.ne').congr fun N => ?_
  rw [Pi.div_apply,← Infrared.cost_scaled,mul_div_mul_left _ _ (pow_ne_zero 2 (mesh_pos N).ne')]

theorem gauge_limit (e : i ≠ j) (hm : 0 < m)
    (hn : Tendsto (fun y => (P y).val) L atTop) :
    Tendsto (fun y => gauge (P y) i j m - beta * Real.log (P y).val)
      L (𝓝 (constant i j m)) := by
  have hN : Tendsto P L atTop := Filter.tendsto_atTop.2 fun Q =>
    hn.eventually (eventually_ge_atTop Q.val)
  refine ((MeshLimit.gauge_limit e hm hn).add ((finite_limit hm i).comp hN)).congr fun y => ?_
  rw [Function.comp_apply,gauge,MeshLimit.gauge,RealWave.response_eq _ _ _ hm.ne',sub_div]
  ring

end ChargeLimit.VectorLoop.Holonomy
