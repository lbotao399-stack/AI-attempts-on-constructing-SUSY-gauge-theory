import SeaChiral.Normal
import SeaChiral.Cell

/-! Side-by-side pointwise estimates with common and individual vacuum divisors. -/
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
variable (r : FixedRegulator) {ι : Type*} (I : Finset ι) (F : ι → Row r.geometry.n)
variable (U : r.gaugeConfig) {t D : ℝ}

def tunedTravel (p : Scan I U t D) :=
  ∑ c ∈ spectrumRows U,
    length (fun m => (factorAt r m : ℂ) * rawAt r I F U p c m)
      (p.size c) (p.mass c)

theorem comparison (ht : 0 < t) (hu : t ≤ 1) {a : ℝ} (ha : 0 < a)
    (p : Scan I U t D) :
    tunedTravel r I F U p ≤ travel r I F U p +
      increment r 0 t * splitBound (density r t U) (SeaIsotropy.aggregate r I F t U) D a := by
  apply le_trans (Finset.sum_le_sum (s:=spectrumRows U) (fun c hc =>
    change_divisor r hu (rawAt r I F U p c) (p.size c) (p.mass c) (p.sorted c hc)
      (p.start c hc) (p.stop c hc) (cell_bound r I F U ht hu ha p hc)))
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  have z := (fraction_range r (show (0:ℝ) ≤ 0 from le_rfl) ht.le hu).1
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_price r I F U ht hu ha p) z)

theorem amount_nn (p : Scan I U t D) : 0 ≤ amount r I F U p :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

theorem travel_nn (p : Scan I U t D) : 0 ≤ travel r I F U p :=
  Finset.sum_nonneg fun _ _ => length_nonneg _ _ _

theorem tunedTravel_nn (p : Scan I U t D) : 0 ≤ tunedTravel r I F U p :=
  Finset.sum_nonneg fun _ _ => length_nonneg _ _ _

#print axioms XuGap.SeaChiral.tunedTravel
#print axioms XuGap.SeaChiral.comparison
#print axioms XuGap.SeaChiral.amount_nn
#print axioms XuGap.SeaChiral.travel_nn
#print axioms XuGap.SeaChiral.tunedTravel_nn

end XuGap.SeaChiral
