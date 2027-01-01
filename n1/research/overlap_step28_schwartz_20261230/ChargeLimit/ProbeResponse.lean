import ChargeLimit.ProbeFixed

/-! Uniform response and the reverse order of limits, stable under linear combinations and temperature factors. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

structure Responds (f : ℝ → ℝ → ℝ) (r : ℝ) : Prop where
  zero : ∀ β, f β 0 = 0
  smooth : ∀ β, DifferentiableAt ℝ (f β) 0
  joint : Tendsto (fun p : ℝ × ℝ => f p.1 p.2 / p.2) punctured (𝓝 r)

namespace Responds
variable {f g : ℝ → ℝ → ℝ} {r s : ℝ}

theorem fixed (h : Responds f r) (β : ℝ) :
    Tendsto (fun t => f β t / t) (𝓝[≠] 0) (𝓝 (_root_.deriv (f β) 0)) := by
  have he := hasDerivAt_iff_tendsto_slope_zero.mp (h.smooth β).hasDerivAt
  simpa only [zero_add,h.zero,sub_zero,smul_eq_mul,div_eq_inv_mul] using he

theorem reversed (h : Responds f r) :
    Tendsto (fun β => _root_.deriv (f β) 0) atTop (𝓝 r) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp h.joint _ (half_pos hε)).curry] with β hβ
  have ht := (h.fixed β).dist (tendsto_const_nhds (x:=r))
  exact (le_of_tendsto ht (hβ.mono fun _ he => he.le)).trans_lt (half_lt_self hε)

lemma add (hf : Responds f r) (hg : Responds g s) :
    Responds (fun β t => f β t + g β t) (r+s) where
  zero := fun β => by rw [hf.zero,hg.zero,add_zero]
  smooth := fun β => (hf.smooth β).add (hg.smooth β)
  joint := by simp only [add_div]; exact hf.joint.add hg.joint

lemma scale (hf : Responds f r) {a : ℝ → ℝ} (ha : Tendsto a atTop (𝓝 s)) :
    Responds (fun β t => a β * f β t) (s*r) where
  zero := fun β => by rw [hf.zero,mul_zero]
  smooth := fun β => ((hf.smooth β).hasDerivAt.const_mul _).differentiableAt
  joint := by
    simp only [mul_div_assoc]
    exact (ha.comp (large.mono_left puncture)).mul hf.joint

lemma const_mul (hf : Responds f r) (s : ℝ) :
    Responds (fun β t => s * f β t) (s*r) :=
  hf.scale tendsto_const_nhds

lemma div_beta (hf : Responds f r) : Responds (fun β t => f β t / β) 0 := by
  have he := hf.scale (tendsto_inv_atTop_zero (𝕜:=ℝ))
  simp only [zero_mul] at he
  simpa only [div_eq_inv_mul] using he

end Responds

end ChargeLimit.Thermal
