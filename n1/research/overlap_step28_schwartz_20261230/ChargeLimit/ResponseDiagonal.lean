import ChargeLimit.ResponseSmooth

/-! Recover the full Fréchet first derivative and the quadratic form from the ray limits. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.SecondVariation

open scoped ContDiff
open Chart (line hessian diag first second)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f : X → ℝ} {u v : X} {t r M a : ℝ}

def read (f : X → ℝ) (u : X) (t : ℝ) := (f (t • u) - f 0) / t^2

lemma linear (h : ContDiffAt ℝ 2 f 0)
    (hl : Tendsto (read f u) (𝓝[≠] 0) (𝓝 a)) :
    fderiv ℝ f 0 u = 0 ∧ diag f 0 u / 2 = a := by
  have hh : Tendsto (ThermalJet.quotient (fun t => f (line 0 u t))) (𝓝[≠] 0) (𝓝 a) := by
    exact hl.congr fun _ => by simp [read,ThermalJet.quotient,line]
  have hd := LogDet.vanishing hh
  have hc : ContDiffAt ℝ 2 f (line 0 u 0) := by rwa [Chart.start]
  have he := (first hc).unique hd
  rw [Chart.start] at he
  have hm : ContDiffAt ℝ 2 (fun t => f (line 0 u t)) 0 :=
    hc.comp 0 (Chart.smooth_line 0 u).contDiffAt
  exact ⟨he,by rw [LogDet.value hm hh,Chart.along h]⟩

lemma stationary (h : ContDiffAt ℝ 2 f 0)
    (hl : ∀ u, ∃ a : ℝ, Tendsto (read f u) (𝓝[≠] 0) (𝓝 a)) :
    fderiv ℝ f 0 = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  exact (linear h (hl u).choose_spec).1

lemma ray (h : ContDiffAt ℝ 2 f 0) (h0 : fderiv ℝ f 0 = 0) (v : X) :
    Tendsto (read f v) (𝓝[≠] 0) (𝓝 (diag f 0 v / 2)) := by
  have hc : ContDiffAt ℝ 2 f (line 0 v 0) := by rwa [Chart.start]
  have hd := first hc
  rw [Chart.start,h0,zero_apply] at hd
  have hm : ContDiffAt ℝ 2 (fun t => f (line 0 v t)) 0 :=
    hc.comp 0 (Chart.smooth_line 0 v).contDiffAt
  have hh := Thermal.Vacuum.quadratic hm hd
  rw [Chart.along h] at hh
  exact hh.congr fun _ => by simp [line,read]

end ChargeLimit.SecondVariation
