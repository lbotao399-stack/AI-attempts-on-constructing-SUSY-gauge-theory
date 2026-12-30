import Mathlib
import XuGap.ActualU1GaugeAdmissionU01
import XuGap.HaarSupport

/-! An anchored Wilson exponential at the original bare coefficient with its entire collar. -/
noncomputable section
namespace XuGap.LocalIndex
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01 XuGap.OriginalMeasure
variable {n : ℕ} [NeZero n]

def chord (U : Mat2) := ‖(1 : Mat2)-U‖

def shifted (β c : ℝ) := β + 2*c

def collarFactor (c : ℝ) (U : Mat2) :=
  collar U / collar 1 * Real.exp (c * chord U ^ 2)

def wilsonRow (β c : ℝ) (U : Mat2) :=
  Real.exp (-(shifted β c) * (chord U ^ 2 / 2)) * collarFactor c U

def rowConstant (β : ℝ) := Real.exp β * collar 1

theorem rowConstant_pos (β : ℝ) : 0 < rowConstant β :=
  mul_pos (Real.exp_pos _) collar_at_one

theorem bare_row (β c : ℝ) (u : SU2) :
    plaquetteWeight β (fundamental u) = rowConstant β * wilsonRow β c (fundamental u) := by
  unfold plaquetteWeight rowConstant wilsonRow collarFactor shifted chord
  rw [fundamental_chord_sq]
  have e : Real.exp (β/2 * traceReal (fundamental u)) =
      Real.exp β * Real.exp (-(β+2*c)*((2-traceReal (fundamental u))/2)) *
      Real.exp (c*(2-traceReal (fundamental u))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [e]
  have : collar 1 ≠ 0 := collar_at_one.ne'
  field_simp
  ring

theorem plaquette_row (β c : ℝ) (U : Config n) (x : Site n) (i j : Fin 4) :
    plaquetteWeight β (plaquette U x i j) =
      rowConstant β * wilsonRow β c (plaquette U x i j) := by
  rw [← plaquette_group_matrix]
  exact bare_row _ _ _

theorem original_admission (β : ℝ) (U : Config n) (h : gaugeDensity β U ≠ 0)
    (x : Site n) (i j : Fin 4) (hij : i < j) :
    chord (plaquette U x i j) < 1/120 :=
  actual_plaquette_admitted β U h x i j hij

#print axioms XuGap.LocalIndex.chord
#print axioms XuGap.LocalIndex.shifted
#print axioms XuGap.LocalIndex.collarFactor
#print axioms XuGap.LocalIndex.wilsonRow
#print axioms XuGap.LocalIndex.rowConstant
#print axioms XuGap.LocalIndex.rowConstant_pos
#print axioms XuGap.LocalIndex.bare_row
#print axioms XuGap.LocalIndex.plaquette_row
#print axioms XuGap.LocalIndex.original_admission

end XuGap.LocalIndex
end
