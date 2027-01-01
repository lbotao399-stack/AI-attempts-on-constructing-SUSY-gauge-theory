import ChargeLimit.ProbeResponse
import ChargeLimit.LeafProduct

/-! Complex first-order responses with continuous moving coefficients. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

structure CResponds (f : ℝ → ℝ → ℂ) (r : ℂ) : Prop where
  zero : ∀ β > 0, f β 0 = 0
  smooth : ∀ β > 0, DifferentiableAt ℝ (f β) 0
  joint : Tendsto (fun p : ℝ × ℝ => f p.1 p.2 / (p.2:ℂ)) punctured (𝓝 r)

namespace CResponds
variable {f g : ℝ → ℝ → ℂ} {r s : ℂ}

theorem fixed (h : CResponds f r) (hb : 0 < β) :
    Tendsto (fun t : ℝ => f β t / (t:ℂ)) (𝓝[≠] 0) (𝓝 (_root_.deriv (f β) 0)) := by
  have he := hasDerivAt_iff_tendsto_slope_zero.mp (h.smooth β hb).hasDerivAt
  simpa only [zero_add,h.zero β hb,sub_zero,Complex.real_smul,Complex.ofReal_inv,
    div_eq_inv_mul] using he

theorem reversed (h : CResponds f r) :
    Tendsto (fun β => _root_.deriv (f β) 0) atTop (𝓝 r) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_gt_atTop 0,(Metric.tendsto_nhds.mp h.joint _ (half_pos hε)).curry]
    with β hb hβ
  have ht := (h.fixed hb).dist (tendsto_const_nhds (x:=r))
  exact (le_of_tendsto ht (hβ.mono fun _ he => he.le)).trans_lt (half_lt_self hε)

lemma add (hf : CResponds f r) (hg : CResponds g s) :
    CResponds (fun β t => f β t + g β t) (r+s) where
  zero := fun β hb => by rw [hf.zero β hb,hg.zero β hb,add_zero]
  smooth := fun β hb => (hf.smooth β hb).add (hg.smooth β hb)
  joint := by simp only [add_div]; exact hf.joint.add hg.joint

lemma mul (hf : CResponds f r) {a : ℝ → ℂ} (ha : ContinuousAt a 0) :
    CResponds (fun β t => f β t * a t) (r * a 0) where
  zero := fun β hb => by rw [hf.zero β hb,zero_mul]
  smooth := fun β hb => (Tree.first_product (hf.smooth β hb).hasDerivAt
    (hf.zero β hb) ha).differentiableAt
  joint := by
    apply (hf.joint.mul (ha.tendsto.comp (small.mono_left puncture))).congr'
    exact Eventually.of_forall fun p => by simp only [Function.comp_apply]; ring

lemma mul_const (hf : CResponds f r) (s : ℂ) :
    CResponds (fun β t => f β t * s) (r*s) :=
  hf.mul continuousAt_const

lemma const_mul (hf : CResponds f r) (s : ℂ) :
    CResponds (fun β t => s * f β t) (s*r) := by
  simpa only [mul_comm s] using hf.mul_const s

lemma ofReal {f : ℝ → ℝ → ℝ} {r : ℝ} (hf : Responds f r) :
    CResponds (fun β t => (f β t : ℂ)) (r:ℂ) where
  zero := fun β _ => by rw [hf.zero,Complex.ofReal_zero]
  smooth := fun β _ => (hf.smooth β).hasDerivAt.ofReal_comp.differentiableAt
  joint := by simpa only [Complex.ofReal_div] using hf.joint.ofReal

end CResponds

end ChargeLimit.Thermal
