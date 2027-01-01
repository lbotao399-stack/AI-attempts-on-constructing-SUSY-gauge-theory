import ChargeLimit.LaplaceConcentration

/-! Concentration for the actual conditional Wilson average above the identity. -/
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

def average (β : ℝ) (c : SU2 → ℝ) (f : Links (Free N) → ℝ) :=
  (∫ F, wilsonWeight β c (fill 1 F) * f F ∂law (Free N)) / TreeHaar.density β c (1:GaugeField N)

theorem average_eq (hc : IsCutoff c) (β : ℝ) (f : Links (Free N) → ℝ) :
    average β c f = mean β c (fun F => prefactor c 1 F * f F) := by
  have he (F : Links (Free N)) :
      wilsonWeight β c (fill 1 F) * f F = Real.exp (β * (Force.faces N).card) *
        ((prefactor c 1 F * f F) * heat β F) := by
    rw [pointwise β hc,integrand,heat]
    ring
  simp only [average,he,integral_const_mul,exact_density β hc,mean,
    mul_div_mul_left _ _ (Real.exp_pos _).ne']

theorem gibbs (hc : IsCutoff c) (hf : Continuous f) :
    Tendsto (fun β => average β c f) atTop (𝓝 (f 1)) := by
  have h : Continuous (fun F => prefactor c 1 F * f F) := (pre_cont hc _).mul hf
  have he := concentrate hc h
  rw [mul_div_cancel_left₀ _ (pre_pos hc N).ne'] at he
  simpa only [average_eq hc] using he

theorem gibbs_remainder (hc : IsCutoff c) (hf : Continuous f) (hk : Vanishes k f) :
    Tendsto (fun β : ℝ => β^k * average β c f) atTop (𝓝 0) := by
  have h : Continuous (fun F => prefactor c 1 F * f F) := (pre_cont hc _).mul hf
  simp only [average_eq hc]
  apply vanish hc h
  intro ε hε
  let M := prefactor c (1 : GaugeField N) 1 + 1
  have hp : 0 < M := by unfold M; linarith [pre_pos hc N]
  have he : prefactor c (1 : GaugeField N) 1 < M := lt_add_one _
  filter_upwards [hk _ (div_pos hε hp),(pre_cont hc _).continuousAt.eventually
    (gt_mem_nhds he)] with F hF hM
  rw [abs_mul,abs_of_nonneg (pre_nn hc _ _)]
  exact (mul_le_mul hM.le hF (abs_nonneg _) hp.le).trans_eq
    (by rw [← mul_assoc,mul_div_cancel₀ _ hp.ne'])

end ChargeLimit.Laplace
