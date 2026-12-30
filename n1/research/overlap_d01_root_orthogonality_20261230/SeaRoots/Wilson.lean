import SeaRoots.Automorphism

/-! The original Wilson kernel, its overlap and the massive Dirac operator all intertwine before any division or restriction on the gauge field. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRoots

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows
variable {n : ℕ} [NeZero n]

variable (g : Frames n) (U : Config n)

theorem turn_shift (i : Fin 4) : turn g (shift U i) = shift (gauge g U) i :=
  (shift_change g U i).symm

theorem turn_wilson : turn g (wilsonH U) = wilsonH (gauge g U) := by
  simp only [wilsonH,wilsonX,wilsonLap,wilsonDiff,chir,map_mul,map_add,map_sum,
    map_sub,map_neg,turn_one,map_smul,turn_spin,turn_star,turn_shift]

theorem turn_overlap : turn g (overlap U) = overlap (gauge g U) := by
  simp only [overlap,chir,map_smul,map_add,turn_one,map_mul,turn_spin,turn_polarity,turn_wilson]

theorem turn_massive (m : ℝ) : turn g (massive U m) = massive (gauge g U) m := by
  simp only [massive,map_smul,map_add,turn_one,turn_overlap]

theorem turn_majorana (m : ℝ) :
    turn g (majoranaMatrix U m) = majoranaMatrix (gauge g U) m := by
  rw [majoranaMatrix,charge,map_mul,turn_spin,turn_massive]
  rfl

#print axioms XuGap.SeaRoots.turn_shift
#print axioms XuGap.SeaRoots.turn_wilson
#print axioms XuGap.SeaRoots.turn_overlap
#print axioms XuGap.SeaRoots.turn_massive
#print axioms XuGap.SeaRoots.turn_majorana

end XuGap.SeaRoots
