import ChargeLimit.ProbeDerivative

/-! Real gauge conditional averages and exact weighted identities, including cutoff zeros. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Model
open Tree (Tangent)
open Forest (optimum)
open Laplace (point Ambient)
open Haar (Edge)
variable {P : ℝ → GaugeField N} {A : Tree.Links N} {D : Tree.Links (N*2)}

variable {f h : GaugeField (N*2) → ℝ} {g : Fields N → ℝ}

def average (β : ℝ) (c : SU2 → ℝ) (f : GaugeField (N*2) → ℝ) (V : GaugeField N) :=
  (∫ F, wilsonWeight β c (fill V F) * f (fill V F) ∂law (Free N)) / TreeHaar.density β c V

lemma scale_average (β : ℝ) (c : SU2 → ℝ) (s : ℝ) (f : GaugeField (N*2) → ℝ) (V : GaugeField N) :
    average β c (fun U => s * f U) V = s * average β c f V := by
  simp only [average,mul_left_comm (wilsonWeight _ _ _) s,integral_const_mul,mul_div_assoc]

lemma weight (β : ℝ) (hc : IsCutoff c) (U : GaugeField (N*2)) :
    wilsonWeight β c U = Real.exp (β * (Force.faces N).card) *
      (wilsonWeight 0 c U * Real.exp (-β*Force.action U)) := by
  rw [Laplace.weight_eq β hc,Laplace.weight_eq 0 hc,zero_mul,Real.exp_zero,one_mul,
    mul_comm (∏ p ∈ Force.faces N, c _),← mul_assoc,← Real.exp_add]
  congr 2
  ring

lemma undivided (hc : IsCutoff c) (V : GaugeField N)
    (h : ∀ U, wilsonWeight β c U * f U = Real.exp (β * (Force.faces N).card) *
      (g (point U) * Real.exp (-β*Force.action U))) :
    average β c f V = normalized β c g V := by
  simp only [average,h,integral_const_mul,Laplace.exact_density β hc,
    mul_div_mul_left _ _ (Real.exp_pos _).ne']
  rfl

lemma multiply (K : Force.Collar c) (β : ℝ) (V : GaugeField N)
    (h : ∀ U, g (point U) = f U) :
    average β c f V = normalized β c (fun X => cutoff K X * g X) V := by
  apply undivided K.valid
  intro U
  rw [weight β K.valid,cutoff_value,h]
  ring

lemma normalize_add {g h : Fields N → ℝ} (hg : Continuous g) (hh : Continuous h)
    (β : ℝ) (c : SU2 → ℝ) (V : GaugeField N) :
    normalized β c (fun X => g X + h X) V = normalized β c g V + normalized β c h V := by
  have hi := (weighted hg β V).integrable_of_hasCompactSupport (μ:=law (Free N)) (HasCompactSupport.of_compactSpace _)
  have hj := (weighted hh β V).integrable_of_hasCompactSupport (μ:=law (Free N)) (HasCompactSupport.of_compactSpace _)
  simp only [normalized,numerator,add_mul,integral_add hi hj,add_div]

lemma normalize_scale (g : Fields N → ℝ) (β : ℝ) (c : SU2 → ℝ) (V : GaugeField N) (s : ℝ) :
    normalized β c (fun X => s * g X) V = s * normalized β c g V := by
  simp only [normalized,numerator,mul_assoc,integral_const_mul,mul_div_assoc]

end Model

end ChargeLimit.Thermal
