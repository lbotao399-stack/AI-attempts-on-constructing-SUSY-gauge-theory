import SeaRoster.Colour

/-! Charge transport on each spectral projection, for complex slot rows of either chirality. -/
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
theorem dual_painted (f : Row n) (c : Colour U) :
    SeaRows.dual (painted f c) = act (heightProjection U c) (SeaRows.dual f) := by
  have e : (heightProjection U c)ᴴ = heightProjection U c := height_self _ _
  rw [SeaRows.dual,painted,Matrix.star_vecMul,e]
  rfl

include a in
theorem transpose_charge (c : ℝ) :
    heightProjection U c * (-ActualFiniteSU2OverlapU01.charge) = (-ActualFiniteSU2OverlapU01.charge) * (heightProjection U c)ᵀ := by
  have h : (heightProjection U c)ᵀ * ActualFiniteSU2OverlapU01.charge = ActualFiniteSU2OverlapU01.charge * heightProjection U c :=
    energy_mask_charge_transpose β U a _
  have r : (ActualFiniteSU2OverlapU01.charge (n:=n)) * -ActualFiniteSU2OverlapU01.charge = 1 := by rw [mul_neg,charge_square,neg_neg]
  have l : (-ActualFiniteSU2OverlapU01.charge (n:=n)) * ActualFiniteSU2OverlapU01.charge = 1 := by rw [neg_mul,charge_square,neg_neg]
  have e := congrArg (fun q : Op n => (-ActualFiniteSU2OverlapU01.charge) * q * (-ActualFiniteSU2OverlapU01.charge)) h
  dsimp only at e
  rw [mul_assoc,mul_assoc,r,mul_one,← mul_assoc (-ActualFiniteSU2OverlapU01.charge) ActualFiniteSU2OverlapU01.charge,l,one_mul] at e
  exact e.symm

include a in
theorem mirror (f : Row n) (c : Colour U) :
    component U (SeaRows.dual (opposite f)) c = component U (SeaRows.dual f) c := by
  have e : act (heightProjection U c)ᵀ (col f) = col (painted f c) := by
    rw [painted,← Matrix.mulVec_transpose]
    rfl
  rw [SeaLocal.component,SeaLocal.component,dual_opposite,mate,← apply_mul,transpose_charge a,apply_mul,e,
    ← dual_painted,dual_norm]
  exact mate_norm _

#print axioms XuGap.SeaRoster.dual_painted
#print axioms XuGap.SeaRoster.transpose_charge
#print axioms XuGap.SeaRoster.mirror

end XuGap.SeaRoster
