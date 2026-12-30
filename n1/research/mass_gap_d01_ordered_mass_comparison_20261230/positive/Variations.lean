import PositiveMass.Shift
import PositiveMass.Choice

/-! Four comparisons on the same mass interval, with fixed or adjusted subtractions. -/
noncomputable section
namespace PositiveMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact LatticeDag.Ordered
variable {tr : Trajectory} {R : Renormalization tr} {D : Notes tr} {i N n B k : ℕ}
variable {z : ℕ → ℕ → Label → Test → ℂ} {w : Word} {η : ℝ}
open OrderedMass
variable {X : Notes tr}

theorem plain_tied (h : stable (rawReading D i N) n B k η (tr.m i N))
    (hw : w ∈ rows n B k) :
    ‖wordVal (carry D) (tiedScalar (carry D) D) i N w - wordVal D.R D.z i N w‖ ≤ η := by
  rw [← raw_0]
  refine h.move hw ?_
  intro K d _ hd he hs
  simp only [raw_m, raw_0] at he hs ⊢
  refine scalar_change hd ?_ hs
  intro p hp
  rw [delta_tied _ _ _ (nonzero_vac tr i N)]
  exact he p hp

theorem order_tied (h : stable (orderedReading X i N) n B k η (tr.m i N))
    (hw : w ∈ rows n B k) :
    ‖wordO (carry X) (follow X) i N w - wordO X.R X.z i N w‖ ≤ η := by
  rw [← ordered_0]
  refine h.move hw ?_
  intro K d _ hd he hs
  simp only [ordered_m] at hs ⊢
  refine ordered_change hd ?_ hs
  intro p hp
  rw [ordered_delta]
  exact he p hp

theorem plain_fixed (h : stable (rawReading D i N) n B k η (tr.m i N))
    (hw : w ∈ rows n B k) :
    ‖wordVal (carry D) D.z i N w - wordVal D.R D.z i N w‖ ≤ η := by
  rw [← raw_m,← raw_0]
  exact h.keep hw

theorem order_fixed (h : stable (orderedReading X i N) n B k η (tr.m i N))
    (hw : w ∈ rows n B k) :
    ‖wordO (carry X) X.z i N w - wordO X.R X.z i N w‖ ≤ η := by
  rw [← ordered_m,← ordered_0]
  exact h.keep hw

theorem tied_mean (D : Notes tr) :
    tiedScalar (carry D.mean) D.mean = mean (carry D) := by
  funext i N V f
  rw [tiedScalar, wordVal_single _ _ (vacuum_reference tr i N)]
  simp only [Notes.mean,meanScalar,sub_self,sub_zero]
  rfl

theorem follow_mean (X : Notes tr) :
    follow (withMeans X) = LatticeDag.Ordered.meanO (carry X) := by
  funext i N V f
  rw [follow, order_single]
  simp only [withMeans, sub_self, sub_zero]
  rfl

theorem correlations
    (h : goodStep D.mean (withMeans X) i N n B k η (tr.m i N))
    (hw : w ∈ rows n B k) :
    ‖Xi.corrA (carry D) i N w - Xi.corrA D.R i N w‖ ≤ η ∧
    ‖corrAO (carry X) i N w - corrAO X.R i N w‖ ≤ η := by
  have hp := plain_tied h.1 hw
  have ho := order_tied h.2 hw
  rw [tied_mean] at hp
  rw [follow_mean] at ho
  exact ⟨hp,ho⟩

#print axioms PositiveMass.plain_tied
#print axioms PositiveMass.order_tied
#print axioms PositiveMass.plain_fixed
#print axioms PositiveMass.order_fixed
#print axioms PositiveMass.tied_mean
#print axioms PositiveMass.follow_mean
#print axioms PositiveMass.correlations

end PositiveMass
end
