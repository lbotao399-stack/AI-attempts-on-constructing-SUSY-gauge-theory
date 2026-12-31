import SeaRatio.Ceiling

/-! Sharp one-sided event bounds in terms of the relative change of the physical partition function. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRatio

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
variable (r : FixedRegulator) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1)
include hx h hy

def increment (r : FixedRegulator) (x y : ℝ) :=
  (SeaZero.volume r y - SeaZero.volume r x) / SeaZero.volume r y

theorem fraction_range : 0 ≤ increment r x y ∧ increment r x y < 1 := by
  have px := vol_positive r hx (h.trans hy)
  have py := vol_positive r (hx.trans h) hy
  unfold increment
  exact ⟨div_nonneg (sub_nonneg.mpr (volume_order r hx h hy)) py.le,
    (div_lt_one py).mpr (sub_lt_self _ px)⟩

theorem two_sided {E : Set ℝ} (he : MeasurableSet E) :
    -(increment r x y * (readings r x).real E) ≤
        (readings r y).real E - (readings r x).real E ∧
    (readings r y).real E - (readings r x).real E ≤
        increment r x y * (ceiling - (readings r x).real E) := by
  have py := vol_positive r (hx.trans h) hy
  obtain ⟨lo,hi⟩ := unnormalized r hx h hy he
  have e : SeaZero.volume r y * increment r x y =
      SeaZero.volume r y - SeaZero.volume r x := mul_div_cancel₀ _ py.ne'
  constructor
  · apply le_of_mul_le_mul_left _ py
    rw [mul_neg,← mul_assoc,e]
    linarith only [lo]
  · apply le_of_mul_le_mul_left _ py
    rw [← mul_assoc _ (increment _ _ _),e]
    linarith only [hi]

theorem event_change {E : Set ℝ} (he : MeasurableSet E) :
    |(readings r y).real E - (readings r x).real E| ≤ increment r x y * ceiling := by
  have d := (fraction_range r hx h hy).1
  obtain ⟨lo,hi⟩ := two_sided r hx h hy he
  exact abs_le.mpr ⟨(neg_le_neg (mul_le_mul_of_nonneg_left
    (event_ceiling r hx (h.trans hy) he) d)).trans lo,
    hi.trans (mul_le_mul_of_nonneg_left (sub_le_self _ measureReal_nonneg) d)⟩

#print axioms XuGap.SeaRatio.increment
#print axioms XuGap.SeaRatio.fraction_range
#print axioms XuGap.SeaRatio.two_sided
#print axioms XuGap.SeaRatio.event_change

end XuGap.SeaRatio
