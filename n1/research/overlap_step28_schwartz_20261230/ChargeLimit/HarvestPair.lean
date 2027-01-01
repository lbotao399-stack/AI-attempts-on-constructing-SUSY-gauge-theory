import ChargeLimit.HarvestArea
import ChargeLimit.AliasIntegrated

/-! Convert the area estimate to MID Wilson units and separate the signed correction at the actual temperature. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator
namespace ChargeLimit.BoxLaw

open Chart (hessian)
open LocalResponse (Coarse steps cross spike lift)
open Fluctuation (gradient SiteColour perturb grad_tangent rateShift)
open Screening (probe shape mesh mesh_pos cosSite sinSite wilsonCost)
open GaugeWave (strand sep corr)
variable {N : ℕ+} {β C B W t : ℝ} {c : SU2 → ℝ} {i j : Fin 4}
  {P : ℝ → GaugeField N} {A : Tree.Links N} {x y cut : Lattice N}
open HardStep (measuredGauge measuredSigned paired mode schurCost coefficient)
variable {α : Type} {l : Filter α} {n : α → ℕ+} {b τ : α → ℝ}

namespace Setup
variable (T : Setup c)
include T

lemma gauge_zero (hb : 0 < β) (i j : Fin 4) (N : ℕ+) :
    measuredGauge β c i j N 0 = evaluate β c (opposite N) i j / (2 * wilsonCost N) := by
  simp only [measuredGauge,paired,Saddle.Matching.wilsonAt,if_true,← T.diagonal hb,mode,
    shape,Bool.false_eq_true,if_true,if_false,evaluate]
  ring

theorem measured :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ {N : ℕ+} {β : ℝ}, 4 ≤ N.val → Band C N β →
      1 ≤ β ∧ ∀ i j, |measuredGauge β c i j N 0| ≤ B := by
  obtain ⟨C,B,hC,hB,h⟩ := T.area
  refine ⟨C,B/2,hC,by positivity,?_⟩
  intro N β hn hb
  obtain ⟨hβ,he⟩ := h hb
  refine ⟨hβ,?_⟩
  intro i j
  have hd := Screening.cost_pos (N:=N) (by omega)
  rw [T.gauge_zero (zero_lt_one.trans_le hβ),abs_div,abs_of_pos (by positivity : 0 < 2 * wilsonCost N),
    div_le_iff₀ (by positivity)]
  exact (he _ _ _).trans ((mul_le_mul_of_nonneg_left
    (HardStep.cost_lower hn) hB.le).trans_eq (by ring))

theorem estimates (e : i ≠ j) :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ {N : ℕ+} {β : ℝ}, 4 ≤ N.val → Band C N β →
      1 ≤ β ∧ |measuredGauge β c i j N 0| ≤ B ∧
      |measuredSigned β c i j N 0 - 2/(3*Real.pi^2) * Real.log N.val| ≤ B := by
  obtain ⟨C,B,hC,hB,h⟩ := T.measured
  obtain ⟨D,hD,hd⟩ := HardStep.logarithm e
  refine ⟨C,B+D,hC,by positivity,?_⟩
  intro N β hn hb
  obtain ⟨hβ,hg⟩ := h hn hb
  refine ⟨hβ,(hg i j).trans (le_add_of_nonneg_right hD.le),?_⟩
  have he := HardStep.difference β c i j N 0
  rw [HardStep.regular] at he
  rw [sub_eq_iff_eq_add'.mp he,add_sub_assoc]
  exact (abs_add_le _ _).trans (add_le_add (hg i j) (hd hn T.profile.valid
    (zero_lt_one.trans_le hβ)))

end Setup

end ChargeLimit.BoxLaw
