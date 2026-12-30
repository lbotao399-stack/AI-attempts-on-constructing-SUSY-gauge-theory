import TriangleIndex
import ShearTriangleSpin

/-! Quantified exclusion on the four-edge family. -/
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

theorem triangle_positive_gap (hn : 54 ≤ N.val) (α : Axis → ℝ)
    (w : LineSite N → ℂ) (hw : (firstLine N triangleLabel α).chir *ᵥ w = w) :
    fluxAngle N/4000 * (star w ⬝ᵥ w).re ≤
      tested (ovEnergy (firstLine N triangleLabel α)) w := by
  let W := firstLine N triangleLabel α
  have h : 20 ≤ N.val := by omega
  have hp := angle_pos N
  have hu := thin_angle hn
  have g := graded_bound (205/100) (408/100) 8 54 _ hp (by linarith) (by norm_num)
    (by linarith) W ((magnetic_safe N triangleLabel α h).2.2 (0,0)) _ _
    (triangle_range W).1 (triangle_range W).2 (triangle_energy h α)
    (triangle_spin W) (triangle_fixed W)
  have r := tested_mono g w
  obtain ⟨a,_,_,d,_⟩ := triangle_weyl N α
  have t := tested_mono (disjoint_floor W _ hp (angle_small h) a d) w
  have p : 129/100 * (star w ⬝ᵥ w).re ≤ tested (triangleSelector W) w :=
    triangle_positive triangleLabel α w hw
  simp only [tested_sub,tested_add,tested_smul,tested_one] at t r
  have z := mul_nonneg hp.le (tested_nonneg w)
  have y : 0 ≤ tested (scalarLap W) w := by linarith
  change _ ≤ tested (ovEnergy W) w
  linarith [mul_le_mul_of_nonneg_right hu y, mul_le_mul_of_nonneg_left p hp.le]

theorem triangle_count (hn : 54 ≤ N.val) (n : ℕ) (even : N.val = 2*n) (e : Order N)
    (α : Axis → ℝ) : CountAt N triangleLabel α :=
  from_negative triangleLabel (by omega) e α
    (graded_exclusion (firstLine N triangleLabel α) (fluxAngle N/4000)
      (div_pos (angle_pos N) (by norm_num)) (triangle_positive_gap hn α))
    (triangle_index (by omega) n even e α)

theorem triangle_witness (β : ℝ) (b : Faces N) (h : Labelled b triangleLabel)
    (hn : 54 ≤ N.val) (n : ℕ) (even : N.val = 2*n) (e : Order N)
    (α : Axis → ℝ) : SignedCounts e triangleLabel α ∧ IntegralWitness β b triangleLabel e α :=
  ⟨signed_counts _ (by omega) e α (triangle_count hn n even e α),
   integral_of_count β b triangleLabel h (by omega) n even e α (triangle_count hn n even e α).1⟩

#print axioms triangle_positive_gap
#print axioms triangle_count
#print axioms triangle_witness
end Actual1655.EvenFlux
