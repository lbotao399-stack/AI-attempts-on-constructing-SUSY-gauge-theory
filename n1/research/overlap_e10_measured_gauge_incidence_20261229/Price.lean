import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.GaugeIncidence
set_option maxHeartbeats 1000000

open Finset
variable {V : Type*} [NormedAddCommGroup V] {ι : Type*}

/-- A fixed finite sequence of correlated projections costs the sum
    of the variation errors. -/
theorem path_budget (n : ℕ) (x : ℕ → V) (e : ℕ → ℝ)
    (h : ∀ i < n, ‖x (i+1) - x i‖ ≤ e i) :
    ‖x n - x 0‖ ≤ ∑ i ∈ range n, e i := by
  rw [← Finset.sum_range_sub x]
  exact (norm_sum_le _ _).trans (sum_le_sum (fun i hi => h i (mem_range.mp hi)))

/-- Absolute summation over placements can follow telescoping within
    each one. No joint coupling of all placements is used. -/
theorem assignment_budget (S : Finset ι) (n : ι → ℕ) (x : ι → ℕ → V)
    (e : ι → ℝ)
    (h : ∀ a ∈ S, ∀ i < n a, ‖x a (i+1) - x a i‖ ≤ e a) :
    (∑ a ∈ S, ‖x a (n a) - x a 0‖) ≤ ∑ a ∈ S, (n a : ℝ) * e a := by
  apply sum_le_sum
  intro a ha
  simpa using path_budget (n a) (x a) (fun _ => e a) (h a ha)

theorem hole_discount (A : Finset ι) (l : ℝ) (n : ι → ℝ)
    (h : ∀ i ∈ A, n i ≤ l) : ∑ i ∈ A, n i ≤ A.card * l := by
  simpa using (sum_le_sum h : (∑ i ∈ A, n i) ≤ ∑ _ ∈ A, l)

/-- Explicit scale count for the neighborhoods discarded in Small (6). -/
theorem tube_price (M a u V0 : ℝ) (ha : M * a = 1) :
    (M * V0 * (1 + u)^4 * (a * u)^4) * M^3 = V0 * (1 + u)^4 * u^4 := by
  calc
    _ = (M * a)^4 * V0 * (1 + u)^4 * u^4 := by ring
    _ = _ := by rw [ha]; ring

theorem restore_sites (x y u v : V) {b e f : ℝ}
    (hu : ‖x - u‖ ≤ b) (hc : ‖u - v‖ ≤ e) (hv : ‖v - y‖ ≤ f) :
    ‖x - y‖ ≤ b + e + f := by
  rw [← dist_eq_norm] at hu hc hv ⊢
  exact (dist_triangle x v y).trans
    (add_le_add ((dist_triangle x u v).trans (add_le_add hu hc)) hv)

#print axioms Overlap.GaugeIncidence.path_budget
#print axioms Overlap.GaugeIncidence.assignment_budget
#print axioms Overlap.GaugeIncidence.hole_discount
#print axioms Overlap.GaugeIncidence.tube_price
#print axioms Overlap.GaugeIncidence.restore_sites

end Overlap.GaugeIncidence
