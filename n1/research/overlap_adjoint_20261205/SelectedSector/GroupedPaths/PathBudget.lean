import GroupedPaths.OneOutput
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! All literal path and output terms, with no cardinality hypothesis on the path types. Only finite partial row sums are assumed. Neither the real nor the complex tsum is used without summability. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open ActualGeneratedPathRow851 ActualRecordPathAssignments851 ActualWickGeneratedBase851
open ActualSignedWickAssignmentRead851 ActualExteriorCoefficientRead851 ActualCanonicalOpenWord851
open ActualWickOrderedRecords851 ActualOrderedPathProduct851 MagneticGrid
variable {n : ℕ} {O : Fin n → Type} {P : (i : Fin n) → Fin n → Type}
    {Out : Type} [LinearOrder Out]

structure Rows (wo : ∀ i, O i → ℝ) (wp : ∀ i j, P i j → ℝ) (s b : ℝ) : Prop where
  opn : ∀ i (u : Finset (O i)), ∑ x ∈ u, wo i x ≤ s
  pair : ∀ i (u : Finset (Sigma (P i))), ∑ x ∈ u, wp i x.1 x.2 ≤ b

variable [Fintype Out]
variable (a : ∀ i, O i → ℂ) (c : ∀ i j, P i j → ℂ) (target : ∀ i, O i → Out)
    (h : ℝ)

variable {wo : ∀ i, O i → ℝ} {wp : ∀ i j, P i j → ℝ} {s b r : ℝ}
    (ho : ∀ i p, ‖a i p‖ ≤ wo i p) (hp : ∀ i j p, ‖c i j p‖ ≤ wp i j p)
    (rows : Rows wo wp s b) (hr : 0 < r) (budget : s + b / (r*h^2) ≤ r)

include ho hp rows hr budget in
theorem partial_mass (u : Finset (∀ i, SlotChoice (O := O) (P := P) i)) :
    (∑ d ∈ u, ∑ out : Finset Out, ‖generatedActualPayload a c target h out d‖) ≤ r^n := by
  exact free_accept_total accept partner u (price wo wp h r) r
    (price_nonneg wo wp hr (fun i x => (norm_nonneg _).trans (ho i x))
      (fun i j x => (norm_nonneg _).trans (hp i j x)))
    (price_accept wo wp h r) (price_row wo wp hr budget rows.opn rows.pair) _
    (assigned_bound a c target h wo wp ho hp hr)

include ho hp rows hr budget in
theorem total_mass :
    Summable (fun d => ∑ out : Finset Out, ‖generatedActualPayload a c target h out d‖) ∧
    (∑' d, ∑ out : Finset Out, ‖generatedActualPayload a c target h out d‖) ≤ r^n := by
  have nonneg : 0 ≤ (fun d => ∑ out : Finset Out, ‖generatedActualPayload a c target h out d‖) :=
    fun _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have bound := partial_mass a c target h ho hp rows hr budget
  exact ⟨summable_of_sum_le nonneg bound, Real.tsum_le_of_sum_le nonneg bound⟩

include ho hp rows hr budget in
theorem summable_payload (out : Finset Out) :
    Summable (generatedActualPayload a c target h out) := by
  have bound := (total_mass a c target h ho hp rows hr budget).1
  refine Summable.of_norm_bounded bound (fun d => ?_)
  exact Finset.single_le_sum (f := fun y => ‖generatedActualPayload a c target h y d‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ out)

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.Rows
#print axioms XuGap.GroupedPaths.partial_mass
#print axioms XuGap.GroupedPaths.total_mass
#print axioms XuGap.GroupedPaths.summable_payload
