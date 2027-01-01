import RareIntegral.Support

/-! Group choices by the set of newly represented edges. The joint price bound has a single exponential of one, independent of all list lengths and output counts. -/
namespace XuGap.RareIntegral
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open Guarded (Record remote picks branches edges fiber fresh)
open ProtectedIntegral (Plan Coefficient Form amplitude sample shield assemble bill)
open MovingIntegral (Input)
open Filter Topology MeasureTheory
open WickJets (priced)
open scoped ContDiff
variable {J T Seed : Type} {s : Finset J} {d N : ℕ} {R t : ℝ}
    (p : Plan s (Fin d)) (blocked : Seed → Finset T) (rows : Fin d → Record T J)
    (a : Coefficient p) (U : Input s) (v z : J → Fin 3 → ℝ)

variable [DecidableEq J] (old added : Finset J)

theorem already (b : ↥(fiber rows old added)) : added ⊆ edges rows b.val := by
  intro j h
  rw [← (Finset.mem_filter.mp b.property).2] at h
  exact (Finset.mem_sdiff.mp h).1

theorem fiber_le (hr : 0 < R) :
    ∑ b : ↥(fiber rows old added), weight p blocked rows z R b.val ≤ Real.exp 1 := by
  change ∑ b ∈ (fiber rows old added).attach, weight p blocked rows z R b.val ≤ _
  rw [Finset.sum_attach (fiber rows old added) (weight p blocked rows z R)]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => weight_nn _ _ _ _ _ _)).trans (weight_le _ _ _ _ hr)

variable {Out : Type} [Fintype Out] (coeff : Out → Coefficient p) {B : ℝ}

omit [DecidableEq J] in
theorem bill_nn : 0 ≤ bill p a U :=
  Finset.prod_nonneg fun _ _ => ProtectedIntegral.amplitude_nn _ _

theorem aggregate (hr : 0 < R) (hB : 0 ≤ B) (h : ∑ i, bill p (coeff i) U ≤ B) :
    ∑ i : ↥(fiber rows old added) × Out,
      bill p (coeff i.2) U * weight p blocked rows z R i.1.val ≤ B * Real.exp 1 := by
  rw [Fintype.sum_prod_type]
  simp only [← Finset.sum_mul,← Finset.mul_sum]
  exact mul_le_mul h (fiber_le p blocked rows z old added hr)
    (Finset.sum_nonneg fun _ _ => weight_nn _ _ _ _ _ _) hB

end
end XuGap.RareIntegral
#print axioms XuGap.RareIntegral.already
#print axioms XuGap.RareIntegral.fiber_le
#print axioms XuGap.RareIntegral.bill_nn
#print axioms XuGap.RareIntegral.aggregate
