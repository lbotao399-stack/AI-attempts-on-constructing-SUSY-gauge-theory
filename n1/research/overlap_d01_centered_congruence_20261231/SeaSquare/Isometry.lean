import SeaSquare.Congruence

/-! The lifted frame has exact squared contraction factor at every height. -/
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
variable (c : Colour U)
include a in
theorem split_star_height : Commute (heightProjection U c) (star (splitRoot U)) := by
  have h := (split_height a c).star_star
  rwa [height_self] at h

include a in
theorem root_mod :
    splitRoot U * star (splitRoot U) * heightProjection U c =
      (SeaFour.rim c:ℂ) • heightProjection U c := by
  have v := congrArg star (split_right a c)
  simp only [star_mul,height_self] at v
  have q := (height_commutes (energy_adj (energy_branch a c.val)) c.val).eq
  rw [mul_assoc,← (split_star_height a c).eq,v,← mul_assoc,split_right a c,
    mul_assoc,q,← mul_assoc,modulus_height a c]

theorem dual_lift (U : Config n) (f : Row n) :
    SeaRows.dual (liftRow U f) = act (star (splitRoot U)) (SeaRows.dual f) := by
  rw [SeaRows.dual,liftRow,Matrix.star_vecMul,Matrix.star_eq_conjTranspose]
  rfl

include a in
theorem area_exact (f : Row n) :
    SeaLocal.component U (SeaRows.dual (liftRow U f)) c ^ 2 =
      SeaFour.rim c * SeaLocal.component U (SeaRows.dual f) c ^ 2 := by
  rw [dual_lift,SeaLocal.component,SeaLocal.component,← apply_mul,(split_star_height a c).eq,
    apply_mul]
  apply Complex.ofReal_injective
  rw [← adj_square,← apply_mul,root_mod a c,apply_smul,inner_smul_right,
    inner_self_eq_norm_sq_to_K,Complex.ofReal_mul]
  norm_cast
  rw [Complex.ofReal_mul]
  rfl

#print axioms XuGap.SeaSquare.split_star_height
#print axioms XuGap.SeaSquare.root_mod
#print axioms XuGap.SeaSquare.dual_lift
#print axioms XuGap.SeaSquare.area_exact

end XuGap.SeaSquare
