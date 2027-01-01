import ChargeLimit.IntegratedIdentity

/-! The leading mark has exactly the derivative of the Schur force. Two temperatures eliminate the cutoff derivative. -/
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

lemma link_zero (hb : β ≠ 0) :
    Tree.responseLink K β r e a 1 = 0 := by
  have h := split_link r e a K hb (1:GaugeField (N*2))
  have he : point (1:GaugeField (N*2)) = base (1:Space N) := by rw [base,Laplace.unit]
  rw [he,balance_zero (bulk_balance r e a K),balance_zero (edge_balance r e a K),
    mul_zero,add_zero] at h
  have hp : 0 < cutoff K (base (1:Space N)) := by
    rw [base,cutoff_value]
    exact Laplace.pre_pos K.valid N
  exact (mul_eq_zero.mp h).resolve_left hp.ne'

lemma weighted_slope (k : Tangent P A) (hb : β ≠ 0) :
    HasDerivAt (fun t => Tree.responseLink K β r e a (path P A t) *
      cutoff K (point (path P A t)))
      (Tree.factor K β * Tree.inducedForce (A a) e * prefactor c (1:GaugeField N) 1) 0 := by
  have hf := (velocity k).force K (Forest.optimum_align A) hb r e a
  have h0 : Tree.responseLink K β r e a (path P A 0) = 0 := by
    rw [(velocity k).cold,link_zero r e a K hb]
  have ht : ContinuousAt (fun t => cutoff K (point (path P A t))) 0 :=
    (cutoff_smooth K N).continuous.continuousAt.comp
      ((Laplace.point_cont _).continuousAt.comp (velocity k).cont)
  apply (Tree.zero_product hf h0 ht).congr_deriv
  rw [(velocity k).cold,cutoff_value,prefactor,Laplace.unit]

theorem bulk_reading (k : Tangent P A) :
    reading c (bulkMark r e a K) P A = Tree.inducedForce (A a) e := by
  apply read_path K.valid
  have h1 := weighted_slope r e a K k one_ne_zero
  have h2 := weighted_slope r e a K k (by norm_num : (2:ℝ) ≠ 0)
  have he (t : ℝ) :
      2*(Tree.responseLink K 2 r e a (path P A t) * cutoff K (point (path P A t))) -
        Tree.responseLink K 1 r e a (path P A t) * cutoff K (point (path P A t)) =
        bulkMark r e a K (point (path P A t)) := by
    rw [mul_comm (Tree.responseLink _ 2 _ _ _ _),mul_comm (Tree.responseLink _ 1 _ _ _ _),
      split_link r e a K (by norm_num : (2:ℝ) ≠ 0),split_link r e a K one_ne_zero]
    ring
  have h := (h2.const_mul 2).sub h1
  simp only [Pi.sub_def,he] at h
  apply h.congr_deriv
  unfold Tree.factor
  ring

end Model

end ChargeLimit.Thermal
