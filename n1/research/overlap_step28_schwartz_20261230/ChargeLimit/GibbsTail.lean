import ChargeLimit.GibbsMean

/-! A probability bound for excursions on the full compact fiber. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Gibbs

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control weighted)
open Forest (linkSq)
variable {V : GaugeField N} {F G : Links (Free N)}

variable {hc : IsCutoff c} {t K ε : ℝ}
  (D : Common β ε t K r hc) (H : Estimate β t K r hc V G)

def event (G : Links (Free N)) (d : ℝ) := {F | d ≤ distSq F G}

def probability (β : ℝ) (c : SU2 → ℝ) (V : GaugeField N) (G : Links (Free N)) (d : ℝ) :=
  (∫ F, (event G d).indicator (weight β c V) F ∂law (Free N)) / TreeHaar.density β c V

include D in
lemma indicator_bound (d : ℝ) (F : Links (Free N)) :
    (event G d).indicator (weight β c V) F ≤ Real.exp (-(t*β*d)) * raised β c V G (t*β) F := by
  have h := weight_nonneg hc β V F
  by_cases hf : F ∈ event G d
  · rw [indicator_of_mem hf,raised,mul_left_comm,← Real.exp_add]
    exact le_mul_of_one_le_right h (Real.one_le_exp
      (by linarith only [mul_le_mul_of_nonneg_left (show d ≤ distSq F G from hf) (mul_pos D.slope D.positive).le]))
  · rw [indicator_of_notMem hf,raised]
    positivity

include D H in
theorem tail (d : ℝ) :
    probability β c V G d ≤ Real.exp (2*K*(m N:ℝ) - t*β*d) := by
  have he : MeasurableSet (event G d) := (isClosed_le continuous_const (dist_cont G)).measurableSet
  have hx := integral_mono ((den_int hc β V).indicator he)
    ((raised_int hc β V G (t*β)).const_mul _) (indicator_bound D d)
  rw [integral_const_mul] at hx
  unfold probability
  rw [div_le_iff₀ (density_pos D H)]
  refine hx.trans ((mul_le_mul_of_nonneg_left (exponential_moment H) (Real.exp_pos _).le).trans ?_)
  rw [← mul_assoc,← Real.exp_add,sub_eq_neg_add]

include D H in
theorem large_deviation (s : ℝ) :
    probability β c V G ((2*K + s)/(t*β) * (m N:ℝ)) ≤ Real.exp (-s*(m N:ℝ)) := by
  refine (tail D H _).trans (le_of_eq (congrArg Real.exp ?_))
  have hb := D.positive
  have ht := D.slope
  field_simp
  ring

end ChargeLimit.Gibbs
