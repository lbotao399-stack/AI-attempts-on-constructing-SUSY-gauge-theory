import ChargeLimit.IntegratedLink
import ChargeLimit.ScoreWard

/-! Both incident links in the original site convention, with the actual logarithmic derivative and its response sign. -/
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

open Equation (coarse)
variable (K : Force.Collar c) (x : Lattice N) (i : Fin 4) (a : Fin 3)

def incident (K : Force.Collar c) (x : Lattice N) (i : Fin 4) (a : Fin 3) (r : Bool) (β : ℝ) :=
  Tree.responseLink K β r (coarse r x i) a

lemma incident_cont (β : ℝ) (r : Bool) (V : GaugeField N) :
    Continuous (fun F => wilsonWeight β c (fill V F) * incident K x i a r β (fill V F)) :=
  link_cont_all _ _ _ _ _ _

lemma incident_sum (β : ℝ) (U : GaugeField (N*2)) :
    Adapter.ward β (wilsonFamily N β K.valid) x i a U =
      (1/2) * (incident K x i a false β U + incident K x i a true β U) := by
  unfold Adapter.ward incident Tree.responseLink
  ring

lemma ward_cont (hc : IsCutoff c) (β : ℝ) (V : GaugeField N) :
    Continuous (fun F => wilsonWeight β c (fill V F) *
      Adapter.ward β (wilsonFamily N β hc) x i a (fill V F)) := by
  obtain ⟨K⟩ := Force.collar hc
  simp only [incident_sum K,mul_left_comm (wilsonWeight _ _ _) (1/2),mul_add (wilsonWeight _ _ _)]
  exact continuous_const.mul
    ((incident_cont K x i a β false V).add (incident_cont K x i a β true V))

lemma ward_average (β : ℝ) (V : GaugeField N) :
    average β c (Adapter.ward β (wilsonFamily N β K.valid) x i a) V =
      (1/2) * (average β c (incident K x i a false β) V +
        average β c (incident K x i a true β) V) := by
  have h (r : Bool) := (incident_cont K x i a β r V).integrable_of_hasCompactSupport
    (μ:=law (Free N)) (HasCompactSupport.of_compactSpace _)
  simp only [average,incident_sum K,mul_left_comm (wilsonWeight _ _ _) (1/2),
    mul_add (wilsonWeight _ _ _),integral_const_mul,integral_add (h false) (h true),
    mul_div_assoc,add_div]

theorem ward (hc : IsCutoff c) (hP : Smooth P) (k : Tangent P A) :
    Responds (fun β t => average β c (Adapter.ward β (wilsonFamily N β hc) x i a) (P t))
      (Tree.symmetricForce (A a) i x) := by
  obtain ⟨K⟩ := Force.collar hc
  have h := ((single false (coarse false x i) a K hP k).add
    (single true (coarse true x i) a K hP k)).const_mul (1/2)
  simp only [ward_average K,incident]
  rw [show Tree.symmetricForce (A a) i x = (1/2) *
    (Tree.inducedForce (A a) (coarse false x i) + Tree.inducedForce (A a) (coarse true x i)) by
    simp only [Tree.symmetricForce,Tree.average,coarse,Bool.false_eq_true,↓reduceIte]; ring]
  exact h

theorem literal (hc : IsCutoff c) (hP : Smooth P) (k : Tangent P A) :
    Responds (fun β t => average β c (Adapter.literal β (wilsonFamily N β hc) x i a) (P t))
      (2*Tree.symmetricForce (A a) i x) := by
  have he (β : ℝ) : Adapter.literal β (wilsonFamily N β hc) x i a =
      fun U => 2 * Adapter.ward β (wilsonFamily N β hc) x i a U :=
    funext fun U => Adapter.coefficient _ _ _ _ _ U
  simp only [he,scale_average]
  exact (ward x i a hc hP k).const_mul _

end Model

end ChargeLimit.Thermal
