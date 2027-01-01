import ChargeLimit.PulseMajor

/-! A quantitative logarithm at the retained mass, with all denominator bounds explicit. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator
namespace ChargeLimit.BoxLaw

open Chart (Index Bounds hessian action here read slot line)
open FreeHessian (I idx)
open LocalResponse (steps Damped Core Coarse cross lift)
open Force (Face faces visits)
open Brascamp.Mesh (Lower Potential Regular Smooth mean covariance cost Centered)
variable {N : ℕ+} {c : SU2 → ℝ} {β r a b t s κ p q K M : ℝ}
variable {i j : I N} {x y z : Index N} {X Y Z : Chart.Field N} {f : Face N}
variable {u v w : Flat N} {W : Chart.Field N} {δ : ℝ}
variable {L : Bounds c} {F G : Flat N → ℝ} {C : ℝ}
open Chart (Box)
open FreeHessian (readL)
open Laplace.Probe (diff)
open FreeHessian (stars)
open Brascamp.Mesh (partialAt)
variable {d e : Coarse N}
variable {c' : SU2 → ℝ} {T : Setup c'} {η : ℝ}
open Brascamp.Mesh (domain density total moment)
open Laplace.Probe (turns Spins)
variable {P Q : Chart.Field N → ℝ}
open Laplace.Probe (Jet)
variable {B D : ℝ}
open Brascamp.Mesh (measurable_domain mean_mono mean_scale mean_const)
open Laplace.Probe (residual residual_smooth residual_vanishes)
variable {m : ℕ}

def logRange (C : ℝ) := min 1 (1/(4*C))

lemma logRange_pos (hc : 0 < C) : 0 < logRange C := by unfold logRange; positivity

def logCost (C : ℝ) := 8*C^2 + C

lemma logCost_pos (hc : 0 < C) : 0 < logCost C := by unfold logCost; positivity

lemma logCost_ge (C : ℝ) : C ≤ logCost C := le_add_of_nonneg_left (by positivity)

lemma divide_two (hp : 1/2 ≤ p) (b : ℝ) : |b/(2*p)| ≤ |b| := by
  rw [abs_div,abs_of_pos (by linarith : 0 < 2*p)]
  exact div_le_self (abs_nonneg _) (by linarith)

lemma relative_quadratic {x : ℝ} (hp : 1/2 ≤ p) (he : |2*(q-p)-b| ≤ C*x^2) :
    |(q/p-1) - b/(2*p)| ≤ C*x^2 := by
  have h : 0 < p := by linarith
  rw [show (q/p-1) - b/(2*p) = (2*(q-p)-b)/(2*p) by field_simp]
  exact (divide_two hp _).trans he

theorem log_quadratic {x : ℝ} (hc : 0 < C) (hp : 1/2 ≤ p)
    (hx : 0 ≤ x) (hs : x ≤ logRange C) (hb : |b| ≤ C*x)
    (he : |2*(q-p)-b| ≤ C*x^2) :
    1/2 ≤ q/p ∧ |-Real.log (q/p) + b/(2*p)| ≤ logCost C * x^2 := by
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hs
  have h₃ := (le_div_iff₀ (by positivity : 0 < 4*C)).mp h₂
  have h₄ := relative_quadratic hp he
  have h₅ := (divide_two hp b).trans hb
  have h₆ : |q/p-1| ≤ 2*C*x := by
    have hh := mul_le_mul_of_nonneg_left (pow_le_of_le_one hx h₁
      (by decide : (2:ℕ) ≠ 0)) hc.le
    linarith only [h₄,h₅,hh,abs_sub_abs_le_abs_sub (q/p-1) (b/(2*p))]
  have h₇ : 1/2 ≤ q/p := by linarith only [(abs_le.mp h₆).1,h₃]
  refine ⟨h₇,?_⟩
  have h₈ := (Laplace.Probe.log_bound h₇).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) h₆ 2) (by norm_num))
  unfold logCost
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp h₄).1,(abs_le.mp h₄).2,(abs_le.mp h₈).1,(abs_le.mp h₈).2]

end ChargeLimit.BoxLaw
