import ChargeLimit.HarvestModes

/-! The integrated pure-gauge paired coefficient is of order N². The estimate is uniform throughout the logarithmic window. -/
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

lemma row (h : ∑ y, (sep i x y:ℝ)^2 * |entry β c (strand N i x) (strand N i y)| ≤ W)
    (cut : Lattice N) (j : Fin 4) :
    |∑ y, (corr cut j x y - corr cut i x y) * entry β c (strand N i x) (strand N i y)| ≤
      (mesh N/2)^2 / 2 * W := by
  have ht := mul_le_mul_of_nonneg_left h (show 0 ≤ (mesh N/2)^2 / 2 by positivity)
  rw [Finset.mul_sum] at ht
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans ht)
  intro y _
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right (GaugeWave.cancellation cut x y i j) (abs_nonneg _)).trans_eq
    (by ring)

theorem Setup.area (T : Setup c) :
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ {N : ℕ+} {β : ℝ}, Band C N β →
      1 ≤ β ∧ ∀ (cut : Lattice N) (i j : Fin 4), |evaluate β c cut i j| ≤ B * (N.val:ℝ)^2 := by
  obtain ⟨C,W,hC,hW,h⟩ := T.subrows 2
  refine ⟨C,Real.pi^2/2*W,hC,by positivity,?_⟩
  intro N β hb
  obtain ⟨hβ,hh⟩ := h hb
  refine ⟨hβ,?_⟩
  intro cut i j
  rw [T.ward (zero_lt_one.trans_le hβ) hb.period,← GaugeWave.count]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ =>
    row (i:=i) (x:=x) (hh (strand N i x) (strand N i)) cut j)

end ChargeLimit.BoxLaw
