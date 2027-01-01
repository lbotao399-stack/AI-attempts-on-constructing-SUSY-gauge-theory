import SeaRoster.Unspent

/-! One original contraction vanishes across distinct positive or zero heights. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRoster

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
open SeaChiral
open SeaMeasured
open SeaFour
open OriginalMeasure.Occupied (fieldKet field_read blade)
variable {n k d : ℕ} [NeZero n] {U : Config n} {β x y t : ℝ}
variable (a : gaugeDensity β U ≠ 0) (ax : Active β U x)
theorem paint_line (A : Op n) (f g : Row n) (c : Colour U) :
    line A (painted f c) g = piece U A f g c := by
  rw [painted,line,piece,line,mul_assoc,Matrix.dotProduct_mulVec (f ᵥ* _),
    Matrix.vecMul_vecMul,Matrix.dotProduct_mulVec]

include ax in
theorem diagonal (f g : Row n) (c e : Colour U) :
    line (SeaRows.raw U x) (painted f c) (painted g e) =
      if c = e then piece U (SeaRows.raw U x) f g c else 0 := by
  have swap := flip_piece ax (energy_raw ax) (raw_charge ax)
  rw [paint_line,swap,piece,paint_line,piece,← mul_assoc]
  by_cases h : c = e
  · subst e
    rw [height_idem,if_pos rfl,swap f g]
    rfl
  rw [separate_heights e.property c.property (fun h' => h (Subtype.ext h'.symm)),
    zero_mul,if_neg h]
  simp [line]

def stroke (f g : Row n) (c e : Colour U) (m : ℝ) : ℂ :=
  if c = e then reading U f (opposite g) c plain m else 0

include ax in
theorem stroke_eq (f g : Row n) (c e : Colour U) :
    stroke f g c e x = ((root c x * root e x : ℝ) : ℂ) *
      line (SeaRows.raw U x) (painted f c) (painted g e) := by
  rw [stroke,diagonal ax]
  split
  · rename_i h
    subst e
    rw [← sq,root_sq,SeaFour.read_eq c.property f _ ax,plain_eq _ _ ax,inverse_partner]
  exact (mul_zero _).symm

#print axioms XuGap.SeaRoster.paint_line
#print axioms XuGap.SeaRoster.diagonal
#print axioms XuGap.SeaRoster.stroke
#print axioms XuGap.SeaRoster.stroke_eq

end XuGap.SeaRoster
