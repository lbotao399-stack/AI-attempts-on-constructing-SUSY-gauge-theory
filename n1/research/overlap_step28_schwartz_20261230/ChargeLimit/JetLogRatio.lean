import ChargeLimit.JetExchange

/-! From logarithmic second variations to centered integral secants at fixed temperature. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.ThermalJet

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open LocalHaar (Space put get)
open Chart (diag hessian)
variable {x : Links E} {u : Space E} {A q : Links E → ℝ} {a t M : ℝ}

open scoped ContDiff
open Chart (line first second hessian)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {f : ℝ × X → ℝ} {p : ℝ × X} {n : ℕ}

open LocalHaar (Env entry)
open Asymptotic (size dim)
variable {F Q : ℝ × Links E → ℝ}

variable {Z : ℝ → ℝ → ℝ} {z L g : ℝ → ℝ} {b v : ℝ}

open Thermal (ratioLog ratioLog_eq ratioLog_limit)

def changeLog (z : ℝ → ℝ) (t : ℝ) := (Real.log (z 0) - Real.log (z t)) / t^2

lemma logarithm (h₀ : 0 < z 0) (ht : 0 < z t) :
    changeLog z t = -(quotient z t / z 0) * ratioLog ((z t-z 0)/z 0) := by
  have he := ratioLog_eq ((z t - z 0)/z 0)
  rw [show 1+(z t-z 0)/z 0 = z t/z 0 by field_simp; ring,
    Real.log_div ht.ne' h₀.ne'] at he
  rw [changeLog,← neg_sub,he,quotient]
  ring

lemma from_log (h₀ : 0 < z 0) (hp : ∀ᶠ t : ℝ in 𝓝[≠] 0, 0 < z t)
    (hl : Tendsto (changeLog z) (𝓝[≠] 0) (𝓝 v)) :
    Tendsto (quotient z) (𝓝[≠] 0) (𝓝 (-v*z 0)) := by
  have hu := hl.mul (punctured.pow 2)
  rw [show (0:ℝ)^2 = 0 by norm_num,mul_zero] at hu
  have hz : Tendsto z (𝓝[≠] 0) (𝓝 (z 0)) := by
    have he := ((hu.const_sub (Real.log (z 0))).rexp)
    rw [sub_zero,Real.exp_log h₀] at he
    apply he.congr'
    filter_upwards [hp,self_mem_nhdsWithin] with t ht hn
    have hn' : t ≠ 0 := hn
    simp only [changeLog,div_mul_cancel₀ _ (pow_ne_zero 2 hn'),sub_sub_cancel,
      Real.exp_log ht]
  have hd := (hz.sub_const (z 0)).div_const (z 0)
  rw [sub_self,zero_div] at hd
  have hr := ratioLog_limit.comp hd
  have ha := (hl.neg.mul_const (z 0)).div hr one_ne_zero
  rw [div_one] at ha
  apply ha.congr'
  filter_upwards [hp,hr.eventually (lt_mem_nhds zero_lt_one)] with t ht hn
  change -(changeLog z t) * z 0 / ratioLog ((z t-z 0)/z 0) = _
  change 0 < ratioLog ((z t-z 0)/z 0) at hn
  rw [logarithm h₀ ht]
  field_simp

end ChargeLimit.ThermalJet
