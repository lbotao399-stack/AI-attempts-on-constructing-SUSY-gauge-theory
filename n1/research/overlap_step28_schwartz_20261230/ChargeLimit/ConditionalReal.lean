import ChargeLimit.ConditionalLinear

/-! Real signed coefficients embed without any positivity assumption on the mark. -/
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

namespace Reads
variable {f g : Observable N} {r s : ℂ}

lemma real {v : ℝ → GaugeField (N*2) → ℝ} {z : ℝ}
    (hv : ∀ β > 0, ∀ V, Continuous (fun F => wilsonWeight β c (fill V F) * v β (fill V F)))
    (hr : Responds (fun β t => average β c (v β) (P t)) z) :
    Reads c P (fun β U => (v β U:ℂ)) (z:ℂ) := by
  constructor
  · intro β hb V
    have h := Complex.continuous_ofReal.comp (hv β hb V)
    simp only [Function.comp_def,Complex.ofReal_mul] at h
    exact h
  apply (CResponds.ofReal hr).congr
  intro β hb t
  simp only [average,averageC,product,← Complex.ofReal_mul,integral_complex_ofReal,
    Complex.ofReal_div]

lemma smooth_real (hc : IsCutoff c) {v : GaugeField (N*2) → ℝ} {z : ℝ}
    (hv : Continuous v) (hr : Responds (fun β t => average β c v (P t)) z) :
    Reads c P (fun _ U => (v U:ℂ)) (z:ℂ) :=
  real (v:=fun _ => v)
    (fun β _ V => (TreeHaar.cont β hc V).mul (hv.comp (TreeHaar.section_cont V))) hr

end Reads

end Model

end ChargeLimit.Thermal
