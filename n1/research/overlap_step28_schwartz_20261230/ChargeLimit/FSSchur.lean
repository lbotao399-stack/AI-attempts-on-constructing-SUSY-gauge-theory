import ChargeLimit.FSPartner
import ChargeLimit.AliasCorrection

/-! The exact constrained normalization preserves both orders in the logarithmic expansion. -/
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
variable {α : Type} {l : Filter α} {n m : α → ℕ+} {a : ℝ}
variable {b d : α → ℝ} {c g : α → SU2 → ℝ}
open HardStep (matter experiment schurCost)
open Screening (wilsonCost)
variable {w : SU2 → ℝ} {τ σ : α → ℝ} {β : ℝ}
open AxialSchur (loss frequency errorScale)

theorem tiny_loss :
    Tendsto (fun N : ℕ+ => (N.val:ℝ) * loss (frequency N)) atTop (𝓝 0) := by
  have hh := tendsto_const_nhds (x:=errorScale) |>.div_atTop real_top
  refine squeeze_zero' ?_ ?_ hh
  · filter_upwards [eventually_four] with N n using
      mul_nonneg (period_pos N).le (AxialSchur.correction (N:=N) (by omega) (by decide : (0:Fin 4) ≠ 1)).2.1.le
  filter_upwards [eventually_four] with N n
  have hp := period_pos N
  have hu := (AxialSchur.correction (N:=N) (by omega) (by decide : (0:Fin 4) ≠ 1)).2.2
  refine (mul_le_mul_of_nonneg_left hu hp.le).trans_eq ?_
  field_simp

theorem exact_cost {f : α → ℝ} {B V : ℝ} (e : i ≠ j)
    (hn : Tendsto (fun y => (n y).val) l atTop)
    (hf : Tendsto (fun y => f y - B * Real.log (n y).val) l (𝓝 V)) :
    Tendsto (fun y => f y * (wilsonCost (n y) / schurCost i j (n y)) - B * Real.log (n y).val)
      l (𝓝 V) := by
  have hN : Tendsto n l atTop := by
    apply Filter.tendsto_atTop.2
    intro P
    exact hn.eventually (eventually_ge_atTop P.val)
  have hr : Tendsto (fun y => ((n y).val:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have ht := (hf.div_atTop hr).add
    ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hr).const_mul B)
  have hu := hf.add (ht.mul (tiny_loss.comp hN))
  rw [mul_zero,add_zero] at hu
  refine hu.congr' ?_
  filter_upwards [hn.eventually (eventually_ge_atTop 4)] with y hy
  have hp := period_pos (n y)
  simp only [Function.comp_apply,id_eq,(AxialSchur.correction (N:=n y) (by omega) e).1]
  field_simp
  ring

end ChargeLimit.FiniteScreen
