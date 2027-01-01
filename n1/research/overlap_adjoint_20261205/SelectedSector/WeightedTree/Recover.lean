import WeightedTree.Vacuum

/-! Keep the original eliminated coordinates beside the reduced physical array. The inverse map recovers the full field even for source rows that are not gauge invariant. -/
namespace XuGap.WeightedTree
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open B7ActualOldPhysicalConjugation B7ActualOldPhysicalColorGauge
open MeasureTheory
open scoped Matrix
variable {n : ℕ} [NeZero n] (g : Site n → SU2) (U : Config n) (β m : ℝ)
open TreePaths (edges retained haar slice frame readback depend separate)
open ActualU1GaugeContinuityU01 (gaugeDensity_continuous)
variable {l p k : ℕ} [NeZero l] [NeZero p]
    (σ : Site p → Equiv.Perm (Fin 4)) (odd : l = 2*(l/2)+1)
    (F : Config (l*p) → Fin k → Slot (l*p) → ℂ)
    (b : ∀ j i, Measurable (fun A => F A j i))
variable (A : Config (l*p)) (t : edges σ l → SU2) (v : retained (edges σ l) → SU2)
open TreePaths (fill reduced)

def arrange := ((separate (edges σ l) A).1, readback σ A)

def restore (l : ℕ) [NeZero l]
    (w : (edges σ l → SU2) × (retained (edges σ l) → SU2)) : Config (l*p) :=
  PatchGap.gauge (depend σ l w.1)⁻¹ (slice (edges σ l) w.2)

theorem assigned : depend σ l (arrange σ A).1 = frame σ A := by
  have a := TreePaths.selected σ (separate (edges σ l) A).1 (separate (edges σ l) A).2
  rw [TreePaths.fill_split] at a
  exact a.symm

include odd in
theorem recover : restore σ l (arrange σ A) = A := by
  rw [restore,assigned]
  change PatchGap.gauge (frame σ A)⁻¹ (slice (edges σ l) (readback σ A)) = A
  rw [TreePaths.reconstruct σ A odd,reduced,PatchGap.gauge_back]

include odd in
theorem kept (e : edges σ l) : restore σ l (t,v) e.val = t e := by
  let B := fill (edges σ l) t 1
  have h : PatchGap.gauge (depend σ l t) B e.val = 1 :=
    TreePaths.tree_one σ B odd e.property
  have k := congrFun (PatchGap.gauge_back B (depend σ l t)) e.val
  rw [PatchGap.gauge,h] at k
  simpa only [restore,PatchGap.gauge,slice,B,fill,dif_pos e.property,Pi.one_apply] using k

end
end XuGap.WeightedTree
#print axioms XuGap.WeightedTree.arrange
#print axioms XuGap.WeightedTree.restore
#print axioms XuGap.WeightedTree.assigned
#print axioms XuGap.WeightedTree.recover
#print axioms XuGap.WeightedTree.kept
