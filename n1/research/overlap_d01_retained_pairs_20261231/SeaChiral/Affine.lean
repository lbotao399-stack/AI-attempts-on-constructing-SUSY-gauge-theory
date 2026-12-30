import SeaChiral.Numerator

/-! The identity component in the affine change keeps the two original projections. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaChiral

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
open SeaLocal
open SeaIsotropy
variable {n : ℕ} [NeZero n] {U : Config n} {β x y c : ℝ}
variable (ax : Active β U x) (ay : Active β U y) (h : x ≤ y)
variable (px : 0 ≤ (vacuum U x).re) (py : 0 ≤ (vacuum U y).re)

def contactAt (U : Config n) (f k : Row n) (c : ℝ) : ℂ :=
  ⟪act (heightProjection U c) (dual f),act (heightProjection U c) (dual k)⟫_ℂ

theorem contact_bound (U : Config n) (f k : Row n) (c : ℝ) :
    ‖contactAt U f k c‖ ≤ component U (dual f) c * component U (dual k) c :=
  norm_inner_le_norm _ _

include ax in
theorem project_right (f k : Row n) (c : ℝ) :
    piece U (center U x) f (partnerRow k) c =
      ⟪dual f,act (center U x * heightProjection U c) (dual k)⟫_ℂ := by
  rw [piece,line_inner,(height_commutes (energy_center ax) c).eq,mate_conjugate]

include ax ay in
theorem affine_line (f k : Row n) (c : ℝ) :
    (SeaRows.cost y c : ℂ) * piece U (center U y) f (partnerRow k) c -
    (SeaRows.cost x c : ℂ) * piece U (center U x) f (partnerRow k) c =
      (((y-x)*(1-c^2):ℝ) : ℂ) * contactAt U f k c := by
  have e := congrArg (fun A : Op n => ⟪dual f,act A (dual k)⟫_ℂ) (affine ax ay c)
  have q (A B : Op n) : act (A-B) (dual k) = act A (dual k) - act B (dual k) := by
    simp only [act,map_sub,LinearMap.sub_apply]
  rw [contactAt,project_inner,project_right ax,project_right ay]
  simpa only [q,apply_smul,inner_sub_right,inner_smul_right] using e

#print axioms XuGap.SeaChiral.contactAt
#print axioms XuGap.SeaChiral.contact_bound
#print axioms XuGap.SeaChiral.project_right
#print axioms XuGap.SeaChiral.affine_line

end XuGap.SeaChiral
