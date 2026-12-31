import SeaChiral.Chain

/-! Changing from the common divisor to the physical divisor at every node costs one monotone scalar variation. -/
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

def factorAt (r : FixedRegulator) (m : ℝ) : ℝ :=
  SeaZero.volume r 0 / SeaZero.volume r m

theorem one_step {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ x) (hu : x ≤ 1) (p q : ℂ) :
    ‖(y:ℂ)*q - (x:ℂ)*p‖ ≤ ‖q-p‖ + (x-y)*‖q‖ := by
  rw [show (y:ℂ)*q - (x:ℂ)*p = (x:ℂ)*(q-p) - ((x-y:ℝ) : ℂ)*q by push_cast; ring]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hx,
    Real.norm_of_nonneg (sub_nonneg.mpr hy)]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hu) le_rfl

theorem factors (r : FixedRegulator) {x y t : ℝ}
    (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ t) (hu : t ≤ 1) :
    0 ≤ factorAt r x ∧ factorAt r y ≤ factorAt r x ∧ factorAt r x ≤ 1 ∧
      factorAt r t ≤ factorAt r y := by
  have z := (volume_pos r).le
  have q := vol_positive r hx (h.trans (hy.trans hu))
  exact ⟨div_nonneg z q.le,
    div_le_div_of_nonneg_left z q (volume_order r hx h (hy.trans hu)),
    (div_le_one q).mpr (volume_order r le_rfl hx (h.trans (hy.trans hu))),
    div_le_div_of_nonneg_left z (vol_positive r (hx.trans h) (hy.trans hu))
      (volume_order r (hx.trans h) hy hu)⟩

theorem endpoint_tax (r : FixedRegulator) {t x y : ℝ}
    (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ t) (hu : t ≤ 1) :
    factorAt r x - factorAt r y ≤ increment r 0 t := by
  have a := factors r hx h hy hu
  have p := vol_positive r ((hx.trans h).trans hy) hu
  rw [increment,sub_div,div_self p.ne']
  exact sub_le_sub a.2.2.1 a.2.2.2

#print axioms XuGap.SeaChiral.factorAt
#print axioms XuGap.SeaChiral.one_step
#print axioms XuGap.SeaChiral.factors
#print axioms XuGap.SeaChiral.endpoint_tax

end XuGap.SeaChiral
