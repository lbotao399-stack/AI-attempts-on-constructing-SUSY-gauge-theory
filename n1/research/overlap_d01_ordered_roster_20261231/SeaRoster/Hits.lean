import SeaRoster.Coordinates

/-! A single high occurrence forces its entire edge to use the restricted price. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRoster

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
open SeaMeasured
open SeaFour
open OriginalMeasure.Occupied (fieldKet field_read blade)
variable {α γ : Type*} {k d : ℕ}
variable (flag : γ → Bool)

def count (p : Fin k → γ) := ∑ i, (flag (p i)).toNat

def passes (s r : ℕ) (a : ℝ) := if 2*s ≤ r+1 then a else 0

def gate (s : ℕ) (p : Fin k → γ) (z : ℝ) : ℝ := passes s (count flag p) z

theorem end_count (p : Fin (k+2) → γ) :
    count flag p = (flag (tip p)).toNat + (flag (nextToLast p)).toNat + count flag (take p) := by
  rw [count,Fin.sum_univ_add,Fin.sum_univ_two]
  unfold count tip nextToLast take
  omega

theorem move_count (p : Fin (k+2) → γ) (i : Fin k) :
    count flag p = (flag (tip p)).toNat + (flag (take p i)).toNat + count flag (bump p i) := by
  have e := move_product (fun c => Multiplicative.ofAdd (flag c).toNat) p i
  apply Multiplicative.ofAdd.injective
  simpa only [count,ofAdd_sum,ofAdd_add] using e

theorem gate_nn (s : ℕ) (p : Fin k → γ) {z : ℝ} (h : 0 ≤ z) :
    0 ≤ gate flag s p z := by unfold gate passes; split <;> positivity

theorem gate_zero (p : Fin k → γ) (z : ℝ) : gate flag 0 p z = z := by
  simp [gate,passes]

#print axioms XuGap.SeaRoster.count
#print axioms XuGap.SeaRoster.passes
#print axioms XuGap.SeaRoster.gate
#print axioms XuGap.SeaRoster.end_count
#print axioms XuGap.SeaRoster.move_count
#print axioms XuGap.SeaRoster.gate_nn
#print axioms XuGap.SeaRoster.gate_zero

end XuGap.SeaRoster
