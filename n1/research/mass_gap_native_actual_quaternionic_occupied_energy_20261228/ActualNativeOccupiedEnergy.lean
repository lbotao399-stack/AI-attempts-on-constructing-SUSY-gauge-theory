import XuGap.ActualNativeOccupiedComparison
import XuGap.ActualNativeTwoComparison
import XuGap.ActualNativeStationaryGraph
namespace XuGap.ActualNativeOccupiedEnergy
noncomputable section
set_option maxHeartbeats 1500000
open scoped BigOperators Matrix
open XuGap.ActualNativeOccupiedComparison XuGap.ActualNativeTwoComparison
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativeStationaryGraph
open XuGap.ActualMagneticGraphBound XuGap.ActualNativeTorusWeight

theorem occupied_comparison_energy (n:ℕ) [NeZero n] (c:ℝ) (hc:0≤c)
    (F H B:Matrix (FullIndex n) (FullIndex n) ℂ) (d e:ℝ) (hd:0≤d) (he:0≤e)
    (hFr:rowBound (stationaryWeight n c) (F-H) d)
    (hFc:colBound (stationaryWeight n c) (F-H) d)
    (hEr:rowBound (stationaryWeight n c) (occupiedHalfOverlap n H-B) e)
    (hEc:colBound (stationaryWeight n c) (occupiedHalfOverlap n H-B) e)
    (v:FullIndex n→ℂ):
    ∑ i,‖(occupiedHalfOverlap n F-B).mulVec v i‖^2≤(d+e)^2*∑ i,‖v i‖^2:=by
  let w:=stationaryWeight n c
  let A:=occupiedHalfOverlap n F
  let D:=occupiedHalfOverlap n H
  have hr:rowBound w (A-D) d:=by
    intro i
    change ∑ j,w i j*‖(occupiedHalfOverlap n F-occupiedHalfOverlap n H) i j‖≤d
    simp only [occupiedHalfOverlap_diff_norm]
    exact hFr i
  have hcol:colBound w (A-D) d:=by
    intro j
    change ∑ i,w i j*‖(occupiedHalfOverlap n F-occupiedHalfOverlap n H) i j‖≤d
    simp only [occupiedHalfOverlap_diff_norm]
    exact hFc j
  exact two_comparison_energy w (fun i j=>torusWeight_ge n c hc i.1 j.1) A D B d e hd he hr hcol hEr hEc v

end
end XuGap.ActualNativeOccupiedEnergy
#print axioms XuGap.ActualNativeOccupiedEnergy.occupied_comparison_energy
