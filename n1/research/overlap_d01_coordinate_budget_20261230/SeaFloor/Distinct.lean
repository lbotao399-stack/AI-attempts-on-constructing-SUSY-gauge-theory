import SeaFloor.Disjoint

/-! Every single spin-colour column of the Wilson commutator has squared norm eight once the two orientations separate. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFloor

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames
variable {n : ℕ} [NeZero n]

theorem unique_direction (hn : 3 ≤ n) (U : Config n) (μ : Fin 4) (i j : Slot n) :
    ‖(shift U μ - star (shift U μ)) i j‖ ^ 2 =
      ‖shift U μ i j‖ ^ 2 + ‖star (shift U μ) i j‖ ^ 2 := by
  rw [Matrix.sub_apply]
  by_cases f : j.1 = advance i.1 μ
  · have b : i.1 ≠ advance j.1 μ := by rw [f]; exact no_return hn _ _
    have z : star (shift U μ) i j = 0 := by simp [Matrix.star_apply,shift,b]
    rw [z]
    simp
  · have z : shift U μ i j = 0 := by simp [shift,f]
    rw [z]
    simp

theorem both_orientations (hn : 3 ≤ n) (U : Config n) (μ : Fin 4) (j : Slot n) :
    columnMass (shift U μ - star (shift U μ)) j = 2 := by
  rw [columnMass]
  simp only [unique_direction hn,Finset.sum_add_distrib]
  change columnMass (shift U μ) j + columnMass (star (shift U μ)) j = 2
  rw [column_id _ _ (actual_shift_unitaryL U μ),
    column_id _ _ (by rw [star_star,actual_shift_unitaryR])]
  norm_num

theorem column_eight (hn : 3 ≤ n) (U : Config n) (j : Slot n) :
    columnMass (defect U) j = 8 := by
  rw [column_split (by omega)]
  norm_num [both_orientations hn]

theorem eight (hn : 3 ≤ n) (U : Config n) :
    square (defect U) = (Fintype.card (Slot n) : ℝ) * 8 := by
  change (∑ j, columnMass (defect U) j) = _
  simp [column_eight hn]

#print axioms XuGap.SeaFloor.unique_direction
#print axioms XuGap.SeaFloor.both_orientations
#print axioms XuGap.SeaFloor.column_eight
#print axioms XuGap.SeaFloor.eight

end XuGap.SeaFloor
