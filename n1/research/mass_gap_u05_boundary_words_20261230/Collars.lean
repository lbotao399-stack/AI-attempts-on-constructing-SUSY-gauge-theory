import BoundaryWords.Slices
import BoundaryWords.Bands

/-! A layer bound valid even when several strips coincide on the torus. -/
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
open scoped Classical

omit [NeZero n] in
theorem band_hit {s : ℕ} (p : s ≤ (coord x a).val) (q : (coord x a).val ≤ s+k) :
    1 ≤ band a s k x := by
  let j := (coord x a).val-s
  have hj : j ∈ Finset.range (k+1) := Finset.mem_range.mpr (by unfold j; omega)
  have e : layer a (s+j) x = 1 := by
    rw [layer,if_pos (by unfold j; omega)]
  rw [← e]
  exact Finset.single_le_sum (f:=fun i => layer a (s+i) x) (fun _ _ => layer_nonneg _ _ _) hj

omit [NeZero n] in
theorem band_size (a : Fin 4) (s k : ℕ) :
    ∑ x : Site n, band a s k x ≤ ((k:ℝ)+1) * (n:ℝ)^3 := by
  unfold band
  rw [Finset.sum_comm]
  have h := Finset.sum_le_sum (s:=Finset.range (k+1)) (fun j _ => layer_size (n:=n) a (s+j))
  simpa [nsmul_eq_mul] using h

def strips (a : Fin 4) (k : ℕ) (x : Site n) :=
  band a (n/2) k x + band a 0 k (reflect a x)

omit [NeZero n] in
theorem strips_nonneg (a : Fin 4) (k : ℕ) (x : Site n) : 0 ≤ strips a k x :=
  add_nonneg (band_nonneg _ _ _ _) (band_nonneg _ _ _ _)

omit [NeZero n] in
theorem strips_hit (h : ¬low a x) (b : ¬inner a k x) : 1 ≤ strips a k x := by
  unfold low at h
  unfold inner at b
  by_cases t : (coord x a).val ≤ n/2+k
  · exact le_add_of_le_of_nonneg (band_hit (by omega) t) (band_nonneg _ _ _ _)
  · refine le_add_of_nonneg_of_le (band_nonneg _ _ _ _) (band_hit (Nat.zero_le _) ?_)
    rw [reflected_val]
    omega

#print axioms BoundaryWords.band_hit
#print axioms BoundaryWords.band_size
#print axioms BoundaryWords.strips
#print axioms BoundaryWords.strips_nonneg
#print axioms BoundaryWords.strips_hit

end BoundaryWords
end
