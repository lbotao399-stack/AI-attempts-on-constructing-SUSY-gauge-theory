import SeaRoots.Orientation
import SeaRoots.Collar
import SeaRoots.Wilson
import SeaRoots.Measure
import SeaRows.SameSea

/-! Invariance holds before integration and with the original normalizer. The inverse identities are used only on the positive sea support. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRoots

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows
variable {n : ℕ} [NeZero n]

theorem invariant_vacuum (d : Geometry) (g : Frames d.n) (U : Config d.n) (m : ℝ) :
    vacuum (gauge g U) m = vacuum U m := by
  rw [vacuum,← turn_majorana,turn_pf,ordered_orientation d,one_mul]
  rfl

theorem invariant_sea (s : ActualU1ResidualStage) (g : Frames s.reference.geometry.n)
    (U : Field s) : sea s (gauge g U) = sea s U := by
  unfold sea
  rw [invariant_density,invariant_vacuum s.reference.geometry]

theorem invariant_bracket (s : ActualU1ResidualStage) (g : Frames s.reference.geometry.n)
    (p : Field s → ℝ) : bracket s (fun U => p (gauge g U)) = bracket s p := by
  unfold bracket links
  rw [← gauge_integral g (fun U => sea s U * p U)]
  simp only [invariant_sea]

variable {β m : ℝ} {U : Config n}

theorem active_change (g : Frames n) (h : Active β U m) : Active β (gauge g U) m :=
  ⟨by rw [invariant_density]; exact h.1,h.2⟩

theorem turn_raw (g : Frames n) (h : Active β U m) :
    turn g (raw U m) = raw (gauge g U) m := by
  calc
    _ = turn g (raw U m) * (massive (gauge g U) m * raw (gauge g U) m) := by
      rw [right_inverse (active_change g h),mul_one]
    _ = _ := by rw [← mul_assoc,← turn_massive,← map_mul,left_inverse h,turn_one,one_mul]

theorem turn_center (g : Frames n) (h : Active β U m) :
    turn g (center U m) = center (gauge g U) m := by
  rw [center,map_mul,map_sub,turn_one,turn_overlap,turn_raw g h]
  rfl

#print axioms XuGap.SeaRoots.invariant_vacuum
#print axioms XuGap.SeaRoots.invariant_sea
#print axioms XuGap.SeaRoots.invariant_bracket
#print axioms XuGap.SeaRoots.active_change
#print axioms XuGap.SeaRoots.turn_raw
#print axioms XuGap.SeaRoots.turn_center

end XuGap.SeaRoots
