import ChargeLimit.LaplaceComparison

/-! A linear reading with the Gaussian factor alone in the integrand and the full exact partition in the denominator. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Laplace

open Haar (Links law)
open Force (chord)
open TreeHaar (Free fill read)
variable {E : Type} [Fintype E] {N : ℕ+} {r R : ℝ} {F G : Links E}

variable {V : GaugeField N} {U : GaugeField (N*2)} {β : ℝ} {c : SU2 → ℝ}

variable {f g : Links (Free N) → ℝ} {k : ℕ}

def mean (β : ℝ) (c : SU2 → ℝ) (f : Links (Free N) → ℝ) :=
  (∫ F, f F * heat β F ∂law (Free N)) / partition β c (1 : GaugeField N)

lemma weighted_int (β : ℝ) (hf : Continuous f) :
    Integrable (fun F => f F * heat β F) (law (Free N)) :=
  (hf.mul (heat_cont β N)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma add (β : ℝ) (c : SU2 → ℝ) (hf : Continuous f) (hg : Continuous g) :
    mean β c (fun F => f F + g F) = mean β c f + mean β c g := by
  simp only [mean,add_mul,integral_add (weighted_int β hf) (weighted_int β hg),add_div]

lemma sub (β : ℝ) (c : SU2 → ℝ) (hf : Continuous f) (hg : Continuous g) :
    mean β c (fun F => f F - g F) = mean β c f - mean β c g := by
  simp only [mean,sub_mul,integral_sub (weighted_int β hf) (weighted_int β hg),sub_div]

lemma scale_mean (β : ℝ) (c : SU2 → ℝ) (t : ℝ) (f : Links (Free N) → ℝ) :
    mean β c (fun F => t * f F) = t * mean β c f := by
  simp only [mean,mul_assoc,integral_const_mul,mul_div_assoc]

lemma pre_mean (β : ℝ) (hc : IsCutoff c) (N : ℕ+) :
    mean β c (prefactor c (1 : GaugeField N)) = 1 :=
  div_self (positive β hc N).ne'

lemma mono (hc : IsCutoff c) (β : ℝ) (hf : Continuous f) (hg : Continuous g)
    (he : ∀ F, |f F| ≤ g F) : |mean β c f| ≤ mean β c g := by
  rw [mean,mean,abs_div,abs_of_pos (positive β hc N)]
  refine div_le_div_of_nonneg_right (abs_integral_le_integral_abs.trans ?_) (positive β hc N).le
  refine integral_mono (weighted_int β hf).abs (weighted_int β hg) (fun F => ?_)
  have hp : 0 < heat β F := Real.exp_pos _
  rw [abs_mul,abs_of_pos hp]
  exact mul_le_mul_of_nonneg_right (he F) hp.le

end ChargeLimit.Laplace
