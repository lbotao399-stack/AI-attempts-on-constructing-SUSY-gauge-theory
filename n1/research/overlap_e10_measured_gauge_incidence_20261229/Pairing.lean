import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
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

variable {ι V : Type*} [DecidableEq ι] [NormedAddCommGroup V]

/-- Mixed derivatives are indexed by subsets, once each. -/
def packet (H : Finset ι) (I : Finset ι → V) : V := ∑ S ∈ H.powerset, I S

omit [DecidableEq ι] in
theorem packet_empty (I : Finset ι → V) : packet ∅ I = I ∅ := by
  simp [packet]

theorem packet_pair (H : Finset ι) (i : ι) (hi : i ∉ H) (I : Finset ι → V) :
    packet (insert i H) I = ∑ S ∈ H.powerset, (I S + I (insert i S)) := by
  rw [packet, sum_powerset_insert hi, sum_add_distrib]

theorem packet_swap {i j : ι} (h : i ≠ j) (I : Finset ι → V) :
    packet {i, j} I = I ∅ + I {i} + I {j} + I {i, j} := by
  rw [packet, sum_powerset_insert (show i ∉ ({j} : Finset ι) by simp [h])]
  have hj : j ∉ (∅ : Finset ι) := by simp
  change (∑ S ∈ (insert j (∅ : Finset ι)).powerset, I S) +
    (∑ S ∈ (insert j (∅ : Finset ι)).powerset, I (insert i S)) = _
  rw [sum_powerset_insert hj, sum_powerset_insert hj]
  simp only [powerset_empty, sum_singleton]
  change I ∅ + I {j} + (I {i} + I {i, j}) = _
  abel

/-- The exponent pays for the signed paired terms, even if each
    uncombined integral can be large. -/
theorem packet_estimate (H : Finset ι) (i : ι) (hi : i ∉ H) (I : Finset ι → V)
    (e : Finset ι → ℝ)
    (h : ∀ S ∈ H.powerset, ‖I S + I (insert i S)‖ ≤ e S) :
    ‖packet (insert i H) I‖ ≤ ∑ S ∈ H.powerset, e S := by
  rw [packet_pair H i hi]
  exact (norm_sum_le _ _).trans (sum_le_sum h)

theorem delete_contacts (H : Finset ι) (I : Finset ι → V) (K : Finset (Finset ι))
    (hK : K ⊆ H.powerset) (e : Finset ι → ℝ)
    (h : ∀ S ∈ H.powerset \ K, ‖I S‖ ≤ e S) :
    ‖packet H I - ∑ S ∈ K, I S‖ ≤ ∑ S ∈ H.powerset \ K, e S := by
  rw [packet, ← sum_sdiff_eq_sub hK]
  exact (norm_sum_le _ _).trans (sum_le_sum h)

omit [DecidableEq ι] in
theorem retain_literal (i : ι) (I : Finset ι → V) {e f : ℝ}
    (h : ‖I ∅ + I {i}‖ ≤ e) (hc : ‖I {i}‖ ≤ f) : ‖I ∅‖ ≤ e + f := by
  calc
    ‖I ∅‖ = ‖(I ∅ + I {i}) - I {i}‖ := by rw [add_sub_cancel_right]
    _ ≤ ‖I ∅ + I {i}‖ + ‖I {i}‖ := norm_sub_le _ _
    _ ≤ e + f := add_le_add h hc

#print axioms Overlap.GaugeIncidence.packet
#print axioms Overlap.GaugeIncidence.packet_empty
#print axioms Overlap.GaugeIncidence.packet_pair
#print axioms Overlap.GaugeIncidence.packet_swap
#print axioms Overlap.GaugeIncidence.packet_estimate
#print axioms Overlap.GaugeIncidence.delete_contacts
#print axioms Overlap.GaugeIncidence.retain_literal

end Overlap.GaugeIncidence
