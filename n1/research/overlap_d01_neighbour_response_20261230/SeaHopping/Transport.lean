import SeaHopping.Selection

/-! Remove just the deterministic seam phase and keep all three colours in the row at the distant site. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaHopping

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaWidths SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
variable {n : ℕ} [NeZero n] {x y : Site n} (p : Walk x y) (i : Fin 4) (a b : Fin 3)

def transport (U : Config n) : Row n := slotRow y i a (adMatrix (readPath U p))

theorem seam_action : boundary p • transport p i a = SeaRoots.segment p i a := by
  funext U j
  simp only [Pi.smul_apply,transport,SeaRoots.segment,slotRow,Matrix.smul_apply]
  split <;> simp

theorem untwist : transport p i a = (boundary p)⁻¹ • SeaRoots.segment p i a := by
  have e : boundary p ≠ 0 := norm_ne_zero_iff.mp (by rw [boundary_unit]; exact one_ne_zero)
  rw [← seam_action,inv_smul_smul₀ e]

theorem transport_cont : Continuous (transport p i a) := by
  rw [untwist]
  exact (continuous_const (y:=(boundary p)⁻¹)).smul (segment_cont p i a)

theorem transport_unit (U : Config n) : ‖col (transport p i a U)‖ = 1 := by
  have h := SeaGeometry.segment_unit p i a U
  rw [untwist,Pi.smul_apply,col_scale,norm_smul,norm_inv,boundary_unit,inv_one,one_mul]
  nlinarith [norm_nonneg (col (SeaRoots.segment p i a U))]

theorem transport_root : Rooted (x,a) (transport p i a) := by
  rw [untwist]
  exact scaled _ (segment_root _ _ _)

theorem transport_fixed (hne : x ≠ y) : SeaEndpoint.FixedAt y (transport p i a) := by
  rw [untwist]
  intro u U
  rw [Pi.smul_apply,Pi.smul_apply,pull_scale,SeaEndpoint.path_fixed hne p i a u U]

#print axioms XuGap.SeaHopping.transport
#print axioms XuGap.SeaHopping.seam_action
#print axioms XuGap.SeaHopping.untwist
#print axioms XuGap.SeaHopping.transport_cont
#print axioms XuGap.SeaHopping.transport_unit
#print axioms XuGap.SeaHopping.transport_root
#print axioms XuGap.SeaHopping.transport_fixed

end XuGap.SeaHopping
