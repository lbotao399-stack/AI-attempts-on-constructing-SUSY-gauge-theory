import AveragedBlock
import KSpinAverage
import MixedFloor
import KIndex

/-! The same angle cutoff now suffices for every finite family. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {N : Side}

theorem triangle_gap_wide (hn : 20 ≤ N.val) (α : Axis → ℝ)
    (w : LineSite N → ℂ) (hw : (firstLine N triangleLabel α).chir *ᵥ w = w) :
    fluxAngle N/400 * (star w ⬝ᵥ w).re ≤
      tested (ovEnergy (firstLine N triangleLabel α)) w := by
  let W := firstLine N triangleLabel α
  have hp := angle_pos N
  have hu := angle_small hn
  obtain ⟨a,_,_,d,_⟩ := triangle_weyl N α
  exact averaged_positive (208/100) (408/100) 8 (98/100) (129/100) _ hp hu
    (by norm_num) (by linarith) (by norm_num) (by linarith)
    W ((magnetic_safe N triangleLabel α hn).2.2 (0,0)) _ _
    (triangle_range W).1 (triangle_range W).2 (triangle_energy hn α) (triangle_average W)
    (disjoint_floor W _ hp hu a d) w (triangle_positive triangleLabel α w hw)

theorem full_positive_gap (hn : 20 ≤ N.val) (α : Axis → ℝ)
    (w : LineSite N → ℂ) (hw : (firstLine N fullLabel α).chir *ᵥ w = w) :
    fluxAngle N/400 * (star w ⬝ᵥ w).re ≤
      tested (ovEnergy (firstLine N fullLabel α)) w := by
  let W := firstLine N fullLabel α
  have hp := angle_pos N
  have hu := angle_small hn
  exact averaged_positive (314/100) (612/100) 12 (137/100) 2 _ hp hu
    (by norm_num) (by linarith) (by norm_num) (by linarith)
    W ((magnetic_safe N fullLabel α hn).2.2 (0,0)) _ _
    (full_range W).1 (full_range W).2 (full_square hn α) (full_average W)
    (full_floor hn α) w (full_positive α w hw)

theorem triangle_count_wide (hn : 20 ≤ N.val) (n : ℕ) (even : N.val = 2*n) (e : Order N)
    (α : Axis → ℝ) : CountAt N triangleLabel α :=
  from_negative triangleLabel hn e α
    (graded_exclusion (firstLine N triangleLabel α) (fluxAngle N/400)
      (div_pos (angle_pos N) (by norm_num)) (triangle_gap_wide hn α))
    (triangle_index hn n even e α)

theorem full_count (hn : 20 ≤ N.val) (n : ℕ) (even : N.val = 2*n) (e : Order N)
    (α : Axis → ℝ) : CountAt N fullLabel α :=
  from_negative fullLabel hn e α
    (graded_exclusion (firstLine N fullLabel α) (fluxAngle N/400)
      (div_pos (angle_pos N) (by norm_num)) (full_positive_gap hn α))
    (full_index hn n even e α)

#print axioms triangle_gap_wide
#print axioms full_positive_gap
#print axioms triangle_count_wide
#print axioms full_count
end Actual1655.EvenFlux
