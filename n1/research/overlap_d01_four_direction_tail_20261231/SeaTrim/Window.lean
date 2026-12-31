import SeaTrim.Leak

/-! A scalar upper bound computed from the unweighted missing area below a chosen height. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaTrim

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
open SeaSquare
variable {d : ℕ} (r : FixedRegulator) (U : r.gaugeConfig)
variable {ι : Type*} (I : Finset ι) (F : ι → Row r.geometry.n)
variable {t b D : ℝ} (ht : 0 < t) (hu : t ≤ 1) (hb : 0 < b)
variable (cap : massSq r I F ≤ D)

def premium (t b : ℝ) := max 0 (1/t - 1/b)

def bill (D t b L : ℝ) := D/b + premium t b * L

theorem premium_nn (t b : ℝ) : 0 ≤ premium t b := le_max_left _ _

theorem bill_nn {L : ℝ} (v : 0 ≤ D) (e : 0 ≤ L) (u : 0 < b) :
    0 ≤ bill D t b L :=
  add_nonneg (div_nonneg v u.le) (mul_nonneg (premium_nn _ _) e)

variable (H R : ι → Row r.geometry.n) {k : ℕ} (h : Split I F H R k U)

include ht hu hb h in
theorem slot_bound (c : ℝ) (hc : c ∈ spectrumRows U) :
    weightAt I R U t c ≤ 1/b * area I F U c +
      premium t b * (if c < b then area I R U c else 0) := by
  have v := rest_area I F H R h c hc
  have u := area_nn I R U c
  rw [weightAt]
  by_cases l : c < b
  · rw [if_pos l]
    have w : SeaLocal.weight t c ≤ 1/b + premium t b := by
      have e : 1/t - 1/b ≤ premium t b := le_max_right _ _
      linarith only [e,SeaLocal.weight_bound ht hu c]
    apply (mul_le_mul_of_nonneg_right w u).trans
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left v (by positivity)) le_rfl
  rw [if_neg l,mul_zero,add_zero]
  exact mul_le_mul (high_weight hb (le_of_not_gt l) ht hu) v u (by positivity)

include ht hu hb h cap in
theorem residual_bound {L : ℝ} (u : leak I R U b ≤ L) :
    action r I R U t ≤ bill D t b L := by
  refine le_trans (Finset.sum_le_sum (slot_bound r U I F ht hu hb H R h)) ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,area_total,bill]
  apply add_le_add _ (mul_le_mul_of_nonneg_left u (premium_nn _ _))
  rw [one_div,← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right cap hb.le

#print axioms XuGap.SeaTrim.premium
#print axioms XuGap.SeaTrim.bill
#print axioms XuGap.SeaTrim.premium_nn
#print axioms XuGap.SeaTrim.bill_nn
#print axioms XuGap.SeaTrim.slot_bound
#print axioms XuGap.SeaTrim.residual_bound

end XuGap.SeaTrim
