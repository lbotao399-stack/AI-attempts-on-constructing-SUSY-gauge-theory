import ChargeLimit.GMTheorem
import ChargeLimit.FSShift

/-! Exact conversion to the Wilson and constrained quadratic costs preserves the finite part of the periodic determinant. -/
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
open Infrared (fractionOf)
variable {α : Type} {l' : Filter α} {n p' : α → ℕ+} {a : ℝ} {τ σ : α → ℝ}

def response (N : ℕ+) (i j : Fin 4) (m : ℝ) :=
  ((traceAt N i j m 1 + traceAt N i j m (-1))/2 - traceAt N i j m 0) / 8

def gauge (N : ℕ+) (i j : Fin 4) (m : ℝ) := response N i j m / Screening.wilsonCost N

def schur (N : ℕ+) (i j : Fin 4) (m : ℝ) := response N i j m / HardStep.schurCost i j N

lemma gauge_eq (N : ℕ+) (i j : Fin 4) (m : ℝ) :
    gauge N i j m = reading N i j m / fractionOf N := by
  have hn := period_pos N
  have he : 8 * Screening.wilsonCost N = (N.val:ℝ)^4 * mesh N ^ 2 * fractionOf N := by
    rw [Screening.wilsonCost,Screening.latticeSq,mesh,
      show 2 * Real.pi / N.val / 2 = Real.pi / N.val by ring,← Infrared.times,fractionOf]
    field_simp
  rw [gauge,response,reading,div_div,div_div,he]

lemma gauge_base (e : i ≠ j) (hm : 0 < m) :
    Tendsto (fun N : ℕ+ => gauge N i j m - beta * Real.log N.val)
      atTop (𝓝 (constant i j m)) := by
  have ht := (asymptotic e hm).add (FiniteScreen.log_vanish.const_mul beta)
  rw [mul_zero,add_zero] at ht
  have hu := ht.div FiniteScreen.cost_limit one_ne_zero
  rw [div_one] at hu
  refine hu.congr' ?_
  filter_upwards [eventually_four] with N hn
  have hp : 0 < fractionOf N := lt_of_lt_of_le (by norm_num) (Infrared.fraction_bounds hn).1
  rw [Pi.div_apply,gauge_eq,beta]
  field_simp
  ring

theorem gauge_limit (e : i ≠ j) (hm : 0 < m) (hn : Tendsto (fun y => (n y).val) l' atTop) :
    Tendsto (fun y => gauge (n y) i j m - beta * Real.log (n y).val)
      l' (𝓝 (constant i j m)) := by
  have hN : Tendsto n l' atTop := Filter.tendsto_atTop.2 fun P =>
    hn.eventually (eventually_ge_atTop P.val)
  exact (gauge_base e hm).comp hN

theorem schur_limit (e : i ≠ j) (hm : 0 < m) (hn : Tendsto (fun y => (n y).val) l' atTop) :
    Tendsto (fun y => schur (n y) i j m - beta * Real.log (n y).val)
      l' (𝓝 (constant i j m)) := by
  refine (FiniteScreen.exact_cost e hn (gauge_limit e hm hn)).congr' ?_
  filter_upwards [hn.eventually (eventually_ge_atTop 4)] with y hy
  rw [gauge,schur,← mul_div_assoc,div_mul_cancel₀ _ (Screening.cost_pos (N:=n y) (by omega)).ne']

end ChargeLimit.VectorLoop.MeshLimit
