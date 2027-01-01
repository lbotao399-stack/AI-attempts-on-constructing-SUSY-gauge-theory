import ChargeLimit.ThermalLog

/-! At fixed inverse temperature every jointly continuous mark has a continuous coefficient integral. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Expansion
variable (D : Expansion N c)

lemma continuous_mean {f : Mark N} (hf : Joint f) (β : ℝ) (c : SU2 → ℝ) :
    Continuous (fun t => mean β c (f t)) := by
  have he : Continuous (Function.uncurry
      (fun t : ℝ => fun F : Space N => f t F * heat β F)) :=
    hf.cont.mul ((Laplace.heat_cont β N).comp continuous_snd)
  have h := continuous_parametric_integral_of_continuous (μ:=law (Free N)) he isCompact_univ
  simp only [MeasureTheory.setIntegral_univ] at h
  exact h.div_const _

lemma continuous_error (β : ℝ) : Continuous (D.error β) :=
  ((continuous_mean D.remainder β c).div_const β).sub (continuous_mean D.residual_cont β c)

def slope (β t : ℝ) (F : Space N) := -β * (D.l F + t * D.b t F)

lemma slope_joint (β : ℝ) : Joint (D.slope β) :=
  Joint.mul (Joint.const continuous_const)
    ((Joint.const D.linear).add ((Joint.id N).mul D.second))

lemma factor (β t : ℝ) (F : Space N) : D.increment β t F = t * D.slope β t F := by
  rw [increment,Phase.change,slope,mul_left_comm]

lemma increment_joint (β : ℝ) : Joint (D.increment β) :=
  Joint.mul (Joint.const continuous_const) D.cont

end Expansion

end ChargeLimit.Thermal
