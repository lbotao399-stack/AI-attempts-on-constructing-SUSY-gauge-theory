import ChargeLimit.IRScreen

/-! Bare massless screening. Both common normalizations and the slope along arbitrary diverging periods. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Infrared

open Matrix
open Dispersion (Spin Momentum Phase phase defect sine mass energy)
open Screening (offset spin prod)
variable {i j : Fin 4} {r s t : ℝ} {u v : Space}
open Annulus (axis index)
open Screening (mesh mesh_pos)
open Propagator (momentum)
variable {N : ℕ+} {k : Lattice N}

theorem conventional (e : i ≠ j) : ∃ C : ℝ, 0 < C ∧
    ∀ {N : ℕ+}, 4 ≤ N.val → ∀ cut : Lattice N,
    |Screening.screening cut i j - 2 / (3 * Real.pi^2) * Real.log N.val| ≤ C := by
  obtain ⟨B,hB,h⟩ := logarithm e
  have hc := Annulus.charge_pos
  have hp := scale_pos
  exact ⟨4 * (B + Annulus.charge * Real.pi) / scale,by positivity,
    fun {_} n cut => compare n (normalized n cut i j) (h n cut)⟩

theorem fourfold (e : i ≠ j) : ∃ C : ℝ, 0 < C ∧
    ∀ {N : ℕ+}, 4 ≤ N.val → ∀ cut : Lattice N,
    |-Screening.vacuum cut i j / (4 * Screening.wilsonCost N) -
      1 / (6 * Real.pi^2) * Real.log N.val| ≤ C := by
  obtain ⟨B,hB,h⟩ := conventional e
  refine ⟨B/4,by positivity,?_⟩
  intro N n cut
  have he := div_le_div_of_nonneg_right (h n cut) (show (0:ℝ) ≤ 4 by norm_num)
  rw [← abs_of_pos (show (0:ℝ)<4 by norm_num),← abs_div,Screening.screening] at he
  rw [abs_of_pos (show (0:ℝ)<4 by norm_num)] at he
  convert! he using 2
  ring

theorem limit (e : i ≠ j) {α : Type} {l : Filter α} {n : α → ℕ+}
    (hn : Tendsto (fun y => (n y).val) l atTop) (cut : ∀ y, Lattice (n y)) :
    Tendsto (fun y => Screening.screening (cut y) i j / Real.log (n y).val)
      l (𝓝 (2/(3 * Real.pi^2))) := by
  obtain ⟨C,_,h⟩ := conventional e
  have hr : Tendsto (fun y => Real.log (n y).val) l atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn)
  have hh := tendsto_const_nhds (x:=C) |>.div_atTop hr
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh
  filter_upwards [hn.eventually (eventually_ge_atTop 4),hr.eventually (eventually_gt_atTop 0)]
    with y hy h₀
  rw [Real.norm_eq_abs,div_sub' h₀.ne',abs_div,abs_of_pos h₀,mul_comm (Real.log _)]
  exact div_le_div_of_nonneg_right (h hy (cut y)) h₀.le

end ChargeLimit.Infrared
