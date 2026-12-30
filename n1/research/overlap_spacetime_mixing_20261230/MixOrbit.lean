import MixMove
import MixDirection
import XuGap.ClusterOperator

/-!
# Simultaneous scalar limits of an arbitrary family of unitary translations
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT
namespace SpacetimeMixing

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem orbit_cluster (U : PoincareRep H) {ι : Type} (F : Ultrafilter ι) (X : ι → E4)
    (v : H) : ∃ z : H, Weak (F : Filter ι) (fun i => U.trans (X i) v) z := by
  let A : ι → H →L[ℂ] H := fun i => (U.trans (X i)).toContinuousLinearEquiv.toContinuousLinearMap
  have b : ∀ i, ‖A i‖ ≤ 1 := by
    intro i
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    change ‖U.trans (X i) x‖ ≤ _
    simp
  exact ⟨XuGap.clusterOperator F A b zero_le_one v, XuGap.clusterOperator_matrix F A b zero_le_one v⟩

#print axioms SpacetimeMixing.orbit_cluster
end SpacetimeMixing
