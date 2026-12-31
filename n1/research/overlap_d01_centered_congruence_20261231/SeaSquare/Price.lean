import SeaSquare.Travel
import SeaSquare.SlotCost
import SeaSquare.Spare

/-! Keep the exact mass travel of each slot in a centered numerator. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaSquare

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
open SeaWidths hiding expansion
open SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
open SeaMeasured
open SeaFour
open OriginalMeasure.Occupied (fieldKet field_read blade)
open SeaRoster
variable {n k d : ℕ} [NeZero n] {U : Config n} {β x y t : ℝ}
variable (a : gaugeDensity β U ≠ 0) (ax : Active β U x)
def ticket (t : ℝ) (c : Colour U) := drift c.val t

def tollK (t : ℝ) (f g : Row n) (c e : Colour U) :=
  if c = e then SeaLocal.weight t c * SeaFour.gain U f (opposite g) c else 0

theorem tollK_nn (t : ℝ) (f g : Row n) (c e : Colour U) :
    0 ≤ tollK t f g c e := by
  unfold tollK
  split
  · exact mul_nonneg (SeaLocal.weight_nonneg _ _) (gain_nn _ _ _ _)
  exact le_rfl

include ax in
theorem ticket_nn (c : Colour U) : 0 ≤ ticket x c := drift_nn ax.1 c.property ax.2.1.le

include ax in
theorem ray_path (f g : Row n) (c e : Colour U) :
    PathBound x (root c x * root e x * tollK x f g c e)
      (ticket x c + ticket x e) (fun m => ray m f g c e) := by
  by_cases h : c = e
  · subst e
    simp only [tollK,if_pos rfl,if_true,ray,← sq,root_sq,← mul_assoc,weight_eq ax]
    exact turn_drift ax.1 c.property f (opposite g) ax.2.1.le ax.2.2
  simp only [tollK,ray,if_neg h,mul_zero]
  exact blank le_rfl (add_nonneg (ticket_nn ax c) (ticket_nn ax e)) (fun _ => rfl)

include ax in
theorem rays_path (f : Fin (2*d) → Row n) (p : Profile U (2*d)) :
    PathBound x (toll p x * majorant (tollK x) d f p)
      (movement (ticket x) p) (rays f p) := by
  have v := variable_bound (ticket x) ray _ (ticket_nn ax) (ray_path ax) d f p
  rw [majorant_scale (B:=tollK x) (fun c : Colour U => root c x)
    (fun _ _ _ _ => rfl)] at v
  exact v

#print axioms XuGap.SeaSquare.ticket
#print axioms XuGap.SeaSquare.tollK
#print axioms XuGap.SeaSquare.tollK_nn
#print axioms XuGap.SeaSquare.ticket_nn
#print axioms XuGap.SeaSquare.ray_path
#print axioms XuGap.SeaSquare.rays_path

end XuGap.SeaSquare
