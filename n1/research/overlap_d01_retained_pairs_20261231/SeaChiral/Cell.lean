import SeaChiral.Envelope

/-! Each height has one price for the whole closed mass interval. -/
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

def priceAt (k : ℝ) (p : Scan I U t D) (c : ℝ) :=
  1/(2*k) * (density r t U * component U (dual (p.right c)) c ^ 2) +
    k/2 * (density r t U * speed U t (dual (synthesis I F (p.coeff c))) c ^ 2)

variable (ht : 0 < t) (hu : t ≤ 1) {k : ℝ} (hk : 0 < k)
include ht hu hk

theorem cell_bound (p : Scan I U t D) {c : ℝ} (hc : c ∈ spectrumRows U)
    (m : ℝ) (hm : m ∈ Set.Icc 0 t) :
    ‖rawAt r I F U p c m‖ ≤ priceAt r I F U k p c :=
  split_cost (mul_nonneg (density_nn r U ht hu) (sq_nonneg _))
    (mul_nonneg (density_nn r U ht hu) (sq_nonneg _)) hk
    (size_squared r _ _ U ht hu hc hm)

theorem sum_price (p : Scan I U t D) :
    ∑ c ∈ spectrumRows U, priceAt r I F U k p c ≤
    splitBound (density r t U) (SeaIsotropy.aggregate r I F t U) D k := by
  unfold priceAt splitBound
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left p.total
    (density_nn r U ht hu)) (by positivity)) (mul_le_mul_of_nonneg_left
      (aggregate_bound r I F ht hu U p.coeff p.unit) (by positivity))

#print axioms XuGap.SeaChiral.priceAt
#print axioms XuGap.SeaChiral.cell_bound
#print axioms XuGap.SeaChiral.sum_price

end XuGap.SeaChiral
