import SeaFloor.Polarity
import SeaFloor.SeaContraction

/-! The commutator budget at a single admissible gauge field uses the original Wilson constant. -/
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
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
variable {n : ℕ} [NeZero n] {U : Config n} {β m : ℝ} (h : Active β U m)

def defect (U : Config n) : Op n := chir * wilsonH U - wilsonH U * chir

theorem defect_remove (U : Config n) :
    defect U = (chir - polarity (wilsonH U)) * wilsonH U -
      wilsonH U * (chir - polarity (wilsonH U)) := by
  rw [defect,sub_mul,mul_sub,(sign_commutes (wilsonH U)).eq]
  abel

theorem defect_price (U : Config n) :
    square (defect U) ≤ 16 * ‖wilsonH U‖ ^ 2 * square (1 - overlap U) := by
  rw [defect_remove]
  apply (square_comm _ _).trans
  rw [square_delta]
  exact le_of_eq (by ring)

include h in
theorem defect_bound : square (defect U) ≤ 796 * square (center U m) := by
  apply (defect_price U).trans
  apply mul_le_mul _ (complement_le h) (square_nonneg _) (by norm_num)
  linarith only [actual_wilson_norm_bound β U h.1]

#print axioms XuGap.SeaFloor.defect
#print axioms XuGap.SeaFloor.defect_remove
#print axioms XuGap.SeaFloor.defect_price
#print axioms XuGap.SeaFloor.defect_bound

end XuGap.SeaFloor
