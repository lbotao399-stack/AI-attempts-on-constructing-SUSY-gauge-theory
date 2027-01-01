import ChargeLimit.IntegratedBulk
import ChargeLimit.IntegratedSplit
import ChargeLimit.ConditionalReal

/-! Uniform conditional response of a single Wilson force, in either positive orientation. -/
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

lemma link_cont_all (β : ℝ) (V : GaugeField N) :
    Continuous (fun F => wilsonWeight β c (fill V F) * Tree.responseLink K β r e a (fill V F)) := by
  by_cases h : β = 0
  · simp only [h,Tree.responseLink,div_zero,zero_mul,mul_zero]
    exact continuous_const
  exact link_cont r e a K h V

theorem single (hP : Smooth P) (k : Tangent P A) :
    Responds (fun β t => average β c (Tree.responseLink K β r e a) (P t))
      (Tree.inducedForce (A a) e) := by
  have h := (responds K.valid hP k (bulk_smooth r e a K) (bulk_balance r e a K)).add
    (responds K.valid hP k (edge_smooth r e a K) (edge_balance r e a K)).div_beta
  rw [bulk_reading r e a K k,add_zero] at h
  have he (β : ℝ) (hb : β ≠ 0) :
      (fun t => average β c (Tree.responseLink K β r e a) (P t)) =
      fun t => normalized β c (bulkMark r e a K) (P t) +
        normalized β c (edgeMark r e a K) (P t) / β :=
    funext fun _ => split_average r e a K hb _
  constructor
  · intro β
    by_cases hb : β = 0
    · simp [hb,average,Tree.responseLink]
    exact (split_average r e a K hb _).trans (h.zero β)
  · intro β
    by_cases hb : β = 0
    · simp only [hb,average,Tree.responseLink,div_zero,zero_mul,mul_zero,integral_zero,zero_div]
      exact (hasDerivAt_const _ _).differentiableAt
    rw [he β hb]
    exact h.smooth β
  apply h.joint.congr'
  filter_upwards [pos.filter_mono puncture] with p hp
  rw [split_average r e a K hp.ne']

theorem single_read (hP : Smooth P) (k : Tangent P A) :
    Reads c P (fun β U => (Tree.responseLink K β r e a U : ℂ))
      (Tree.inducedForce (A a) e : ℂ) :=
  Reads.real (v:=fun β => Tree.responseLink K β r e a)
    (fun _ _ => link_cont_all r e a K _) (single r e a K hP k)

end Model

end ChargeLimit.Thermal
