import SeaSquare.Square

/-! Change both field rows by the same mass-independent matrix. -/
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
open SeaRoster
variable {n k d : ℕ} [NeZero n] {U : Config n} {β x y t : ℝ}
variable (a : gaugeDensity β U ≠ 0) (ax : Active β U x)
variable (c : Colour U)
def liftRow (U : Config n) (f : Row n) := f ᵥ* splitRoot U

theorem lift_left (A : Op n) (f g : Row n) :
    line A (liftRow U f) g = line (splitRoot U * A) f g := by
  rw [liftRow,line,line,mul_assoc,Matrix.dotProduct_mulVec (f ᵥ* _),
    Matrix.vecMul_vecMul,Matrix.dotProduct_mulVec]

include a in
theorem lift_right {A : Op n} (sym : Aᵀ * ActualFiniteSU2OverlapU01.charge =
    ActualFiniteSU2OverlapU01.charge * A) (h : Commute (splitRoot U) A) (f g : Row n) :
    line A f (liftRow U g) = line (splitRoot U * A) f g := by
  have q : (splitRoot U * A)ᵀ * ActualFiniteSU2OverlapU01.charge =
      ActualFiniteSU2OverlapU01.charge * (splitRoot U * A) := by
    rw [Matrix.transpose_mul,mul_assoc,split_charge a,← mul_assoc,sym,mul_assoc,h.eq]
  rw [flip_row sym,lift_left,flip_row q,neg_neg]

include ax in
theorem lift_piece (f g : Row n) :
    piece U (SeaRows.raw U x) (liftRow U f) (liftRow U g) c =
      piece U (center U x) f g c := by
  have v := height_charge ax c.val (energy_raw ax) (raw_charge ax)
  have h := (split_height ax.1 c).symm.mul_right (split_raw ax)
  rw [piece,piece,lift_right ax.1 v h,lift_left,← mul_assoc,split_square ax.1,
    ← mul_assoc,← (height_commutes (energy_limb ax.1) c.val).eq,mul_assoc,
    limb,((Commute.one_left _).sub_left (overlap_raw ax)).eq]
  rfl

include ax in
theorem lift_line (f g : Row n) (e : Colour U) :
    inverseLine x (liftRow U f) (liftRow U g) c e = kernelEntry x f g c e := by
  rw [inverseLine,diagonal ax,lift_piece ax c,kernelEntry]

#print axioms XuGap.SeaSquare.liftRow
#print axioms XuGap.SeaSquare.lift_left
#print axioms XuGap.SeaSquare.lift_right
#print axioms XuGap.SeaSquare.lift_piece
#print axioms XuGap.SeaSquare.lift_line

end XuGap.SeaSquare
