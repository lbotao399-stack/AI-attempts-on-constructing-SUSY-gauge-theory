import WilsonPatch.FaceLink
import WilsonPatch.Triangle

/-!
# Simultaneous Haar integration of the selected twisted plaquettes
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open Finset MeasureTheory Filter
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure gaugeHaar)
open XuGap.ActualFiniteSU2OverlapU01 (Site Link Config SU2 coord advance)
open XuGap.ActualMicroscopicRowsU01 (retreat retreat_advance)
open XuGap.ActualU1WilsonFrameU01 (advance_retreat advance_coord_other)
variable {n : ℕ} [NeZero n]

theorem test_cont (w : Twist n) {φ : Link n → SU2 → ℝ} (c : ∀ r, Continuous (φ r))
    (s : Finset (Link n)) :
    Continuous (fun A => ∏ r ∈ s, φ r (route w (picked r) A)) := by
  exact continuous_finset_prod _ fun r _ => (c r).comp (route_cont w _)

theorem selected_means (w : Twist n) {φ : Link n → SU2 → ℝ} (c : ∀ r, Continuous (φ r))
    (s : Finset (Link n)) (q : s ⊆ pivots n) :
    (∫ A, (∏ r ∈ s, φ r (route w (picked r) A)) ∂linkMeasure n) =
      ∏ r ∈ s, ∫ u, φ r u ∂gaugeHaar := by
  exact triangular_mean priority (pivots n) (fun r A => φ r (route w (picked r) A))
    (fun r => ∫ u, φ r u ∂gaugeHaar) (fun i => (c i).comp (route_cont w _))
    (fun i a A => average_pivot w (c i) A a)
    (fun _ a _ b e h u A => congrArg _ (other_route w u A a b e h)) s q

theorem full_product (w : Twist n) {f : SU2 → ℝ} (c : Continuous f) :
    (∫ A, (∏ r ∈ pivots n, f (route w (picked r) A)) ∂linkMeasure n) =
      (∫ u, f u ∂gaugeHaar)^(3*n^4-3) := by
  rw [selected_means w (φ:=fun _ => f) (fun _ => c) _ (Subset.refl _),prod_const,pivot_count]

#print axioms XuGap.MagneticGrid.WilsonPatch.test_cont
#print axioms XuGap.MagneticGrid.WilsonPatch.selected_means
#print axioms XuGap.MagneticGrid.WilsonPatch.full_product

end XuGap.MagneticGrid.WilsonPatch
