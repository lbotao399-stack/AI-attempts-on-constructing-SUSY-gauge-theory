import SeaSquare.Numerator

/-! A continuous choice at the unit height, with the correct value at a zero mode. -/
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
def divider (z : ℝ) : ℝ := (Real.sqrt (2*z^2+2*z))⁻¹

theorem divider_cancel {z : ℝ} (h : 0 < z) :
    (divider z:ℂ) * ((divider z:ℂ) * (2*(z:ℂ)^2+2*(z:ℂ))) = 1 := by
  have p : 0 < 2*z^2+2*z := by positivity
  have q : divider z * (divider z * (2*z^2+2*z)) = 1 := by
    rw [← mul_assoc,← sq,divider,inv_pow,Real.sq_sqrt p.le,inv_mul_cancel₀ p.ne']
  exact_mod_cast q

def branch (U : Config n) (c : ℝ) : Op n :=
  (divider (SeaFour.rim c):ℂ) • (limb U + (SeaFour.rim c:ℂ) • 1)

theorem branch_unit (U : Config n) : branch U 1 = 0 := by
  simp [branch,divider,SeaFour.rim]

include a in
theorem rim_strict (e : c.val ≠ 1) : 0 < SeaFour.rim c := by
  have s := SeaFour.rim_sq a c.property
  have t := height_nonneg c.property
  rcases (SeaFour.rim_nn c).eq_or_lt with z|z
  · exfalso
    exact e (by nlinarith)
  exact z

include a in
theorem square_height :
    branch U c * branch U c * heightProjection U c = limb U * heightProjection U c := by
  by_cases e : c.val = 1
  · rw [e,branch_unit,zero_mul,zero_mul,limb,top_complement (show Active β U 1 from
      ⟨a,one_pos,le_rfl⟩)]
  rw [branch,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,
    num_square _ _ _ (limb_real a c) (limb_mod a c),smul_smul _ (_:ℂ) (_:Op n),
    smul_smul]
  have q := divider_cancel (rim_strict a c e)
  rw [← mul_assoc] at q
  rw [q,one_smul]

include a in
theorem modulus_height :
    branch U c * star (branch U c) * heightProjection U c =
      (SeaFour.rim c:ℂ) • heightProjection U c := by
  by_cases e : c.val = 1
  · simp [e,branch_unit,SeaFour.rim]
  rw [branch,star_smul,Complex.star_def,Complex.conj_ofReal,smul_mul_assoc,mul_smul_comm,
    smul_mul_assoc,smul_mul_assoc,num_mod _ _ _ (limb_real a c) (limb_mod a c)]
  simp only [smul_smul,← mul_assoc]
  have q := divider_cancel (rim_strict a c e)
  rw [← mul_assoc] at q
  rw [q,one_mul]

#print axioms XuGap.SeaSquare.divider
#print axioms XuGap.SeaSquare.divider_cancel
#print axioms XuGap.SeaSquare.branch
#print axioms XuGap.SeaSquare.branch_unit
#print axioms XuGap.SeaSquare.rim_strict
#print axioms XuGap.SeaSquare.square_height
#print axioms XuGap.SeaSquare.modulus_height

end XuGap.SeaSquare
