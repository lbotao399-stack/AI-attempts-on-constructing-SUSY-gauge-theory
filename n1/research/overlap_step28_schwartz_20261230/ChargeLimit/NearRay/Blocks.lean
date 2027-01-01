import ChargeLimit.Bulk.Analytic
import ChargeLimit.FlatCost.Physical
import ChargeLimit.FlatDet.Estimate

/-! Keep the squared angle cost under only a maximum-angle restriction in the complex disk. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.NearRay

open Matrix
open ComplexLink (Patch block)
open FlatCost (Budget scaled)
open Bulk (count)
open Chart.Coordinates (vector vector_bound)
open scoped NNReal
variable {N : ℕ+} {cut : Lattice N} {A : Tree.Links N} {z : ℂ} {P : Patch} {r d : ℝ}

lemma blocks (cut : Lattice N) (k : Fin 4) (h : ‖A‖ * ‖z‖ < P.radius) :
    ComplexLink.Small (block cut k A z) (ComplexLink.cost P A z k) := by
  have ht (x : Lattice N) : ‖vector A (x,k)‖ * ‖z‖ < P.radius :=
    (mul_le_mul_of_nonneg_right (vector_bound _ _) (norm_nonneg _)).trans_lt h
  constructor
  · intro x i j
    rw [block,Matrix.smul_apply,norm_smul,ComplexLink.mark_norm,one_mul]
    exact P.scale (ht x) _ _
  intro x i
  rw [block,Matrix.smul_apply,norm_smul,ComplexLink.mark_norm,one_mul]
  exact P.diagonal (ht x) _

def price (P : Patch) (A : Tree.Links N) (z : ℂ) : ℝ≥0 :=
  ⟨Real.sqrt (count N) * (P.K * (‖A‖ * ‖z‖)), by have := P.pos; positivity⟩

lemma layer (P : Patch) (A : Tree.Links N) (z : ℂ) (k : Fin 4) :
    ∑ x, (ComplexLink.cost P A z k x)^2 ≤ (price P A z:ℝ)^2 := by
  have hp := P.pos
  refine (Finset.sum_le_sum fun x _ => pow_le_pow_left₀
    (show 0 ≤ ComplexLink.cost P A z k x by unfold ComplexLink.cost; positivity)
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (vector_bound A (x,k)) (norm_nonneg z)) hp.le) 2).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,TreeHaar.card_sites]
  change _ = (Real.sqrt (count N) * (P.K * (‖A‖ * ‖z‖)))^2
  rw [mul_pow (Real.sqrt _),Real.sq_sqrt (by positivity)]
  rfl

lemma kernel (cut : Lattice N) (h : ‖A‖ * ‖z‖ < P.radius) :
    Budget cut (scaled (price P A z))
      (ComplexLink.wilson cut A z - Relative.core cut) (1/1024) := by
  rw [ComplexLink.wilson,add_sub_cancel_left]
  exact FlatCost.assemble (f:=fun i => ComplexLink.forward cut i A z)
    (b:=fun i => ComplexLink.backward cut i A z) fun i =>
      FlatCost.two_ways (blocks cut i h) (ComplexLink.shift N i) cut
        (layer P A z i)

end ChargeLimit.NearRay
