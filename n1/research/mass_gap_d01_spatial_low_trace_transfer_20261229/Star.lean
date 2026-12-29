import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.Trace
set_option maxHeartbeats 1000000

open Finset

/-- After both row substitutions, there is no negative power of the
parameter. The only edge with two marked ends is zero by chirality. -/
theorem paired_scaling (p q : Bool) (z τ : ℂ) (tn : τ ≠ 0)
    (same : p = true → q = true → z = 0) :
    (if p then τ⁻¹ else τ) * (if q then τ⁻¹ else τ) * z =
      (if p || q then 1 else τ^2) * z := by
  cases p <;> cases q <;> simp [tn,sq] at same ⊢
  simp [same]

variable {ι : Type*}

/-- Continuous extension of one matching to the starred reading. -/
theorem limiting_matching (s : Finset ι) (x z : ι → ℂ) (p : ι → Bool) :
    Filter.Tendsto (fun t : ℝ =>
      ∏ i ∈ s, (x i + (if p i then 1 else (t:ℂ)^2) * z i))
      (nhds 0) (nhds (∏ i ∈ s, (x i + (if p i then z i else 0)))) := by
  let f := fun t : ℝ => ∏ i ∈ s, (x i + (if p i then 1 else (t:ℂ)^2) * z i)
  have h : Continuous f := by
    apply continuous_finset_prod
    intro i _
    cases e : p i <;> simp <;> fun_prop
  have eq : f 0 = ∏ i ∈ s, (x i + (if p i then z i else 0)) := by
    refine prod_congr rfl ?_
    intro i _
    cases e : p i <;> simp
  have h0 := h.tendsto 0
  rw [eq] at h0
  exact h0

/-- For one fixed unsigned matching, multiply by the inverse exterior
exponential on precisely the edges with no marked endpoint. -/
theorem remove_edges [DecidableEq ι] (s : Finset ι)
    (L H : ι → ℂ) (keep : ι → Bool) :
    (∑ T ∈ s.powerset, (∏ i ∈ T, if keep i then 0 else -H i) *
       ∏ i ∈ s \ T, (L i + H i)) =
      ∏ i ∈ s, (L i + if keep i then H i else 0) := by
  rw [← prod_add (fun i => if keep i then 0 else -H i) (fun i => L i + H i)]
  refine prod_congr rfl ?_
  intro i _
  cases e : keep i <;> simp

/-- A single high pair is priced by the omitted operator norm,
including against a retained output row. -/
theorem high_price {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (x : E) (y : F) (z : ℂ) (q H M : ℝ) (qp : 0 < q) (hp : 0 ≤ H)
    (op : q * ‖z‖ ≤ H * (‖x‖ * ‖y‖))
    (rows : ‖x‖^2 ≤ q * M^2) (rows' : ‖y‖^2 ≤ q * M^2) :
    ‖z‖ ≤ H * M^2 := by
  have a : ‖x‖ * ‖y‖ ≤ q * M^2 := by nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  apply le_of_mul_le_mul_left _ qp
  exact op.trans ((mul_le_mul_of_nonneg_left a hp).trans_eq (by ring))

#print axioms Overlap.Trace.paired_scaling
#print axioms Overlap.Trace.limiting_matching
#print axioms Overlap.Trace.remove_edges
#print axioms Overlap.Trace.high_price

end Overlap.Trace
