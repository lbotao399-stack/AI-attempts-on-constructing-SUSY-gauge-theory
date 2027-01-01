import SeaRatio.Directions

/-! Exact trace and column energy of the Wilson matrix, including lattices of side two. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRatio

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
open ActualU1WilsonGapAlgebraU01.WilsonFrame
variable {n : ℕ} [NeZero n] (hn : 2 ≤ n) (U : Config n)

include hn

theorem wilson_entry (i : Slot n) : wilsonX U i i = 3 := by
  simp [wilson_decomposition, Matrix.sum_apply, direction_zero hn]

theorem wilson_trace :
    (Matrix.trace (wilsonX U)).re = 3 * (Fintype.card (Slot n) : ℝ) := by
  simp [Matrix.trace, wilson_entry hn, mul_comm]

theorem wilson_square_entry (i j : Slot n) :
    ‖wilsonX U i j‖ ^ 2 = (if i = j then (9 : ℝ) else 0) +
      ∑ μ : Fin 4, ‖direction U μ i j‖ ^ 2 := by
  by_cases e : i = j
  · subst i
    rw [wilson_entry hn]
    norm_num [direction_zero hn,Complex.norm_of_nonneg]
  rw [wilson_decomposition, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne e,
    smul_zero,zero_add,Matrix.sum_apply,if_neg e,zero_add]
  by_cases a : ∃ μ, Adjacent i.1 j.1 μ
  · obtain ⟨μ,hμ⟩ := a
    have z (ν : Fin 4) (hne : ν ≠ μ) : direction U ν i j = 0 :=
      directional_entry _ _ _ _ (fun hν => hne (axis_unique hn hν hμ))
    rw [Finset.sum_eq_single μ (fun ν _ f => z ν f) (by simp),
      Finset.sum_eq_single μ (fun ν _ f => by rw [z ν f]; simp) (by simp)]
  · push_neg at a
    simp [fun μ => directional_entry U μ i j (a μ)]

theorem wilson_column (j : Slot n) : columnMass (wilsonX U) j = 13 := by
  simp only [columnMass,wilson_square_entry hn,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i μ => ‖direction U μ i j‖ ^ 2)]
  have h (μ : Fin 4) : (∑ i, ‖direction U μ i j‖ ^ 2) = 1 :=
    column_id _ j (unit_direction U μ)
  norm_num [h]

theorem wilson_square :
    square (wilsonX U) = 13 * (Fintype.card (Slot n) : ℝ) := by
  change (∑ j, columnMass (wilsonX U) j) = _
  simp [wilson_column hn,mul_comm]

#print axioms XuGap.SeaRatio.wilson_entry
#print axioms XuGap.SeaRatio.wilson_trace
#print axioms XuGap.SeaRatio.wilson_square_entry
#print axioms XuGap.SeaRatio.wilson_column
#print axioms XuGap.SeaRatio.wilson_square

end XuGap.SeaRatio
