import ChargeLimit.ToneRow
import ChargeLimit.ToneSum

/-! Uniform Wilson units for the full gauge part of the first correction. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.GaugeWave

open LocalResponse (Coarse steps cross spike kernel)
open Screening (probe shape tone mesh mesh_pos phaseOf rootOf)
open Fluctuation (gaugeForm)
variable {N : ℕ+} {i j : Fin 4} {x y cut : Lattice N} {c : SU2 → ℝ} {n : ℕ}
open Screening (cosSite sinSite wilsonCost)
variable {u W : ℝ}

theorem area (hc : IsCutoff c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ+}, 1 < N.val → ∀ (cut : Lattice N) (i j : Fin 4),
      |evaluate c cut i j| ≤ C * (N.val:ℝ)^2 := by
  obtain ⟨W,hw,h⟩ := moment hc
  refine ⟨Real.pi^2/2 * W,by positivity,?_⟩
  intro N n cut i j
  rw [ward hc n,← count]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => row h cut x i j)

theorem wilson (hc : IsCutoff c) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ+}, 4 ≤ N.val → ∀ (cut : Lattice N) (i j : Fin 4),
      |evaluate c cut i j / (2 * wilsonCost N)| ≤ C := by
  obtain ⟨C,hC,h⟩ := area hc
  refine ⟨C/2,by positivity,?_⟩
  intro N n cut i j
  have hn : 1 < N.val := by omega
  have hd := Screening.cost_pos hn
  rw [abs_div,abs_of_pos (by positivity : 0 < 2 * wilsonCost N),div_le_iff₀ (by positivity)]
  refine (h hn cut i j).trans ((mul_le_mul_of_nonneg_left (HardStep.cost_lower n) hC.le).trans_eq ?_)
  ring

end ChargeLimit.GaugeWave
