import ChargeLimit.ThermalExpansion

/-! Cancel both linear averages exactly. The remaining term is little-oh of beta times the squared amplitude. -/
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

lemma three {f g h : Space N → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) (β a b : ℝ) (c : SU2 → ℝ) :
    mean β c (fun F => f F + a * g F + b * h F) =
      mean β c f + a * mean β c g + b * mean β c h := by
  have hg' : Continuous (fun F => a * g F) := continuous_const.mul hg
  have hh' : Continuous (fun F => b * h F) := continuous_const.mul hh
  have he : Continuous (fun F => f F + a * g F) := hf.add hg'
  rw [Laplace.add _ _ he hh',Laplace.add _ _ hf hg',Laplace.scale_mean,Laplace.scale_mean]

lemma mass_eq (hc : IsCutoff c) (β t : ℝ) :
    D.mass β t = 1 + t^2 * mean β c (D.h t) := by
  rw [mass,funext (D.taylor t),three (Laplace.pre_cont hc 1) D.first
    (D.remainder.slice t),Laplace.pre_mean β hc,D.cancel_q,mul_zero,add_zero]

def residual (t : ℝ) (F : Space N) :=
  D.q t F * D.b t F + (D.j F + t * D.h t F) * D.l F

lemma residual_cont : Joint D.residual :=
  (D.cutoff.mul D.second).add (((Joint.const D.first).add
    ((Joint.id N).mul D.remainder)).mul (Joint.const D.linear))

lemma residual_zero : D.residual 0 1 = 0 := by simp [residual,D.flat,D.vanish]

lemma formula (β t : ℝ) (F : Space N) :
    D.q t F * (1+D.increment β t F) = D.q t F + (-β*t) * (prefactor c 1 F * D.l F)
      + (-size β t) * D.residual t F := by
  simp only [residual,increment,Phase.change,size,D.taylor]
  ring

def error (β t : ℝ) := mean β c (D.h t) / β - mean β c (D.residual t)

theorem identity (hc : IsCutoff c) (hb : 0 < β) (t : ℝ) :
    D.linearized β t = 1 + size β t * D.error β t := by
  have hv : Continuous (fun F => prefactor c 1 F * D.l F) := (Laplace.pre_cont hc 1).mul D.linear
  have he := D.mass_eq hc β t
  rw [mass] at he
  rw [linearized,funext (D.formula β t),three (D.cutoff.slice t) hv
    (D.residual_cont.slice t),D.cancel_a,he,error,size]
  field_simp
  ring

theorem error_zero (hc : IsCutoff c) :
    Tendsto (fun p : ℝ × ℝ => D.error p.1 p.2) both (𝓝 0) := by
  have h := ((D.remainder.mean_limit hc).div_atTop large).sub (D.residual_cont.mean_limit hc)
  rwa [D.residual_zero,zero_div,sub_zero] at h

end Expansion

end ChargeLimit.Thermal
