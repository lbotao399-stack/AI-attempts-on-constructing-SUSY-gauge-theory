import ChargeLimit.IntegratedIdentity

/-! Actual score insertion as the sum of two normalized smooth numerators. -/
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

open Equation (spot)
open Adapter (legacy)
open Tree (pulse)
variable {g : Fields N → ℝ} (r : Bool) (e : Edge N) (a : Fin 3)

variable (K : Force.Collar c)

def forceMark (β : ℝ) (X : Fields N) :=
  bulkMark r e a K X + β⁻¹ * edgeMark r e a K X

lemma force_weight (hb : β ≠ 0) (U : GaugeField (N*2)) :
    wilsonWeight β c U * Tree.responseLink K β r e a U =
      Real.exp (β * (Force.faces N).card) *
        (forceMark r e a K β (point U) * Real.exp (-β*Force.action U)) := by
  rw [weight β K.valid,← cutoff_value K,forceMark,← split_link r e a K hb]
  ring

lemma link_cont (hb : β ≠ 0) (V : GaugeField N) :
    Continuous (fun F => wilsonWeight β c (fill V F) * Tree.responseLink K β r e a (fill V F)) := by
  simp only [force_weight r e a K hb]
  have h : Continuous (forceMark r e a K β) :=
    (bulk_smooth r e a K).continuous.add (continuous_const.mul (edge_smooth r e a K).continuous)
  exact continuous_const.mul (weighted h β V)

theorem split_average (hb : β ≠ 0) (V : GaugeField N) :
    average β c (Tree.responseLink K β r e a) V =
      normalized β c (bulkMark r e a K) V + normalized β c (edgeMark r e a K) V / β := by
  rw [undivided K.valid V (force_weight r e a K hb)]
  have hh : Continuous (fun X => β⁻¹ * edgeMark r e a K X) :=
    continuous_const.mul (edge_smooth r e a K).continuous
  unfold forceMark
  rw [normalize_add (bulk_smooth r e a K).continuous hh,normalize_scale,div_eq_inv_mul]

end Model

end ChargeLimit.Thermal
