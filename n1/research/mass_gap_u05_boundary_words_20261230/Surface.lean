import BoundaryWords.Area
import BoundaryWords.ModeSum

/-! The remaining action is bounded by a constant times time times area. It has an exponentially small tail by range. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
open ThermalWords
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
variable {a μ : Fin 4} {x y : Site n} {d k : ℕ} {U V : Config n}
variable {u β s t : ℝ}
open scoped Classical ComplexOrder
variable {l : ℕ}

theorem area_weight (hn : EvenBox n) (s : gaugeDensity β U ≠ 0) (a : Fin 4) (k : ℕ) :
    radius^k * |edgePart a k U| ≤ 192 * (n:ℝ)^3 := by
  calc
    _ ≤ radius^k * (48*((k:ℝ)+1)*(n:ℝ)^3) :=
      mul_le_mul_of_nonneg_left (edge_bound hn s _ _) (pow_nonneg (by norm_num [radius]) _)
    _ = 48*(n:ℝ)^3 * (radius^k * ((k:ℝ)+1)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (range_weight k) (by positivity)).trans
      (le_of_eq (by ring))

theorem area_bound (hn : EvenBox n) (s : gaugeDensity β U ≠ 0) (hu : 0 ≤ u)
    (a : Fin 4) (d : ℕ) : |surface a u d U| ≤ 1536*u*(n:ℝ)^3 :=
  (bounded_average (by positivity) (area_weight hn s a) hu d).trans (le_of_eq (by ring))

theorem edge_tail (hn : EvenBox n) (s : gaugeDensity β U ≠ 0) (a : Fin 4) (h : l ≤ k) :
    radius^k * |edgePart a k U| ≤ 384 * (n:ℝ)^3 * fading^l := by
  calc
    _ ≤ radius^k * (48*((k:ℝ)+1)*(n:ℝ)^3) :=
      mul_le_mul_of_nonneg_left (edge_bound hn s _ _) (pow_nonneg (by norm_num [radius]) _)
    _ = 48*(n:ℝ)^3 * (radius^k * ((k:ℝ)+1)) := by ring
    _ ≤ 48*(n:ℝ)^3 * (8 * fading^l) :=
      mul_le_mul_of_nonneg_left ((range_tail k).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num [fading]) (by norm_num [fading]) h)
        (by norm_num))) (by positivity)
    _ = _ := by ring

#print axioms BoundaryWords.area_weight
#print axioms BoundaryWords.area_bound
#print axioms BoundaryWords.edge_tail

end BoundaryWords
end
