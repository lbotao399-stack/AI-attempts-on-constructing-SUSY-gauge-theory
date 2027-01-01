import ChargeLimit.AsymCut

/-! Measurability, a compact bound and continuity at the base point for the localized real amplitude. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Asymptotic

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open LocalHaar (Space put get)
open Chart (diag hessian)
variable {x : Links E} {u : Space E} {A q : Links E → ℝ} {a t M : ℝ}

namespace Window
variable (D : Window E) (P : Phase A)

def factor (q : Links E → ℝ) (u : Space E) := D.w u * (D.cut (put u) * q (put u))
def amp (q : Links E → ℝ) := D.U.indicator (D.factor q)

lemma factor_cont (hq : Continuous q) : ContinuousOn (D.factor q) D.U :=
  D.cont.mul (((D.cut_cont.mul hq).comp (LocalHaar.put_cont E)).continuousOn)

lemma amp_measurable (hq : Continuous q) : Measurable (D.amp q) := by
  have he : D.amp q = D.U.piecewise (D.factor q) 0 := by
    funext v
    by_cases hv : v ∈ D.U <;> simp [amp,hv]
  rw [he]
  exact (D.factor_cont hq).measurable_piecewise continuous_zero.continuousOn measurableSet_closedBall

lemma amp_bound (hq : Continuous q) : ∃ M : ℝ, 0 ≤ M ∧ ∀ u, |D.amp q u| ≤ M := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn (D.factor_cont hq)
  refine ⟨max 0 C,le_max_left _ _,fun u => ?_⟩
  by_cases h : u ∈ D.U
  · rw [amp,indicator_of_mem h,← Real.norm_eq_abs]
    exact (hC u h).trans (le_max_right _ _)
  rw [amp,indicator_of_notMem h,abs_zero]
  exact le_max_left _ _

lemma amp_limit (hq : Continuous q) :
    Tendsto (D.amp q) (𝓝 0) (𝓝 (D.w 0 * q 1)) := by
  have hu : D.U ∈ 𝓝 (0:Space E) := closedBall_mem_nhds _ D.pos
  have ht := ((D.factor_cont hq).continuousAt hu).tendsto
  have he : D.factor q 0 = D.w 0 * q 1 := by rw [factor,LocalHaar.put_zero,D.cut_one,one_mul]
  rw [he] at ht
  refine ht.congr' ?_
  filter_upwards [hu] with u h
  exact (indicator_of_mem h _).symm

lemma near (h : D.amp q u ≠ 0) : u ∈ D.U ∧ dist (put u) 1 ≤ D.d := by
  have hu : u ∈ D.U := by_contra fun hn => h (indicator_of_notMem hn _)
  rw [amp,indicator_of_mem hu,factor] at h
  exact ⟨hu,D.where_cut (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).2).1⟩

end Window

end ChargeLimit.Asymptotic
