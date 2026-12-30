import SeaChiral.Chain

/-! An absolute bound and a variation bound use the same row energy and two different vacuum numerators. -/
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

variable (ht : 0 < t) (hu : t ≤ 1) {k : ℝ} (hk : 0 < k)
include ht hu hk

theorem amount_le (p : Scan I U t D) :
    amount r I F U p ≤ splitBound (density r t U) (SeaIsotropy.aggregate r I F t U) D k := by
  apply accountable r I F U ht hu (density_nn r U ht hu) hk p
  intro c hc
  exact size_squared r _ _ U ht hu hc
    ⟨p.start c hc, ((p.sorted c hc) (Nat.zero_le _)).trans (p.stop c hc)⟩

theorem travel_le (p : Scan I U t D) :
    travel r I F U p ≤
      2 * splitBound (density r t U - density r 0 U) (SeaIsotropy.aggregate r I F t U) D k := by
  rw [mul_comm,← div_le_iff₀ (by norm_num : (0:ℝ) < 2),travel,Finset.sum_div]
  apply accountable r I F U ht hu (sub_nonneg.mpr (baseline r U ht hu)) hk p
  intro c hc
  rw [div_pow,div_le_iff₀ (by norm_num : (0:ℝ) < 2^2)]
  unfold rawAt
  have e := variation_squared r (synthesis I F (p.coeff c)) (p.right c) U ht hu hc
    (p.size c) (p.mass c) (p.sorted c hc) (p.start c hc) (p.stop c hc)
  exact e.trans (le_of_eq (by ring))

#print axioms XuGap.SeaChiral.amount_le
#print axioms XuGap.SeaChiral.travel_le

end XuGap.SeaChiral
