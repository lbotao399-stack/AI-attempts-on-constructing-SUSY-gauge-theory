import SeaLocal.Resolvent
import SeaLocal.Transfer

/-! Signed, ordered, singly centered words and two native height estimates. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaLocal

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
variable {n : ℕ} [NeZero n] {U : Config n} {β x y c : ℝ}
variable (ax : Active β U x) (ay : Active β U y)

include ax

theorem vacuum_line (f k : Row n) (c : ℝ) :
    sliced U x f (partnerRow k) c =
      -((vacuum U x).re : ℂ) * piece U (center U x) f (partnerRow k) c := by
  have e : ((vacuum U x).re : ℂ) = vacuum U x := by
    apply Complex.ext
    · rfl
    · rw [Complex.ofReal_im,ActualU2VacuumSign.vacuum_im_zero _ U ax.1]
  rw [actual_slice ax,e,neg_mul]

theorem block_bound (f k : Row n) (c : ℝ) :
    ‖piece U (center U x) f (partnerRow k) c‖ ≤
    speed U x (dual f) c * component U (dual k) c := by
  rw [block_line (energy_center ax),mate_conjugate]
  exact norm_inner_le_norm _ _

include ay

theorem double_bound (f k : Row n) (c : ℝ) :
    ‖piece U (center U x * center U y) f (partnerRow k) c‖ ≤
    speed U x (dual f) c * speed U y (dual k) c := by
  rw [block_line (product_commutes ax ay),mate_conjugate,star_mul,apply_mul (star _),adj_left]
  apply le_trans (norm_inner_le_norm _ _)
  rw [center_length ay]
  exact le_rfl

theorem block_change (f k : Row n) (c : ℝ) :
    piece U (center U x) f (partnerRow k) c - piece U (center U y) f (partnerRow k) c =
      ((y-x:ℝ):ℂ) * piece U (center U x * center U y) f (partnerRow k) c := by
  simp only [piece,line_inner,← inner_sub_right,← LinearMap.sub_apply,act,← map_sub,← mul_sub,
    center_change ax ay,mul_smul_comm,map_smul,LinearMap.smul_apply,inner_smul_right]

#print axioms XuGap.SeaLocal.vacuum_line
#print axioms XuGap.SeaLocal.block_bound
#print axioms XuGap.SeaLocal.double_bound
#print axioms XuGap.SeaLocal.block_change

end XuGap.SeaLocal
