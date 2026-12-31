import SeaLocal.Interval

/-! Conditional rapid comparison in one period, simultaneously for every pair of labels and every pair of inner masses. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaLocal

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
variable {D : ℝ} (hD : 0 < D) {p : ℕ} {τ K w : ℕ → ℝ}
    (r : ℕ → FixedRegulator) (period : ∀ᶠ i in atTop, periodOf (r i) = D)
    (growth : Tendsto τ atTop atTop)
    (costs : ∀ᶠ i in atTop, 0 ≤ K i ∧ K i ≤ (τ i)^p ∧ w i ≤ Real.exp (-2*τ i))
    (source : ∀ᶠ i in atTop, probeMass (r i) (τ i) ≤ 1 ∧
      Budget (r i) (probeMass (r i) (τ i)) (costAt (K i) (w i) (τ i)))

include hD period growth costs source

theorem uniform_records (a : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ j k : Slot (r i).geometry.n, ∀ x z : ℝ,
    0 ≤ x → x ≤ probeMass (r i) (τ i)/2 → 0 ≤ z → z ≤ probeMass (r i) (τ i)/2 →
    (τ i)^a * (fullChange (r i) j k x z / SeaZero.volume (r i) 0) < ε := by
  have lim : Tendsto (fun i => 2/D^2 * ((τ i)^(a+p) * Real.exp (-τ i))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (a+p)).comp growth).const_mul (2/D^2))
  filter_upwards [period,costs,source,growth.eventually (eventually_ge_atTop 0),
    lim.eventually (gt_mem_nhds he)] with i hi hK hs ht hi'
  intro j k x z hx hx' hz hz'
  have q := interval (r i) j k hs.1 hs.2 hx hx' hK.1 hK.2.2 hz hz'
  rw [hi] at q
  apply lt_of_le_of_lt _ (show 2/D^2 * ((τ i)^(a+p) * Real.exp (-τ i)) < ε from hi')
  apply (mul_le_mul_of_nonneg_left q (pow_nonneg (show 0 ≤ τ i from ht) a)).trans
  rw [pow_add]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK.2.1 (Real.exp_pos _).le) (sq_pos_of_pos hD).le)
      (by norm_num : (0:ℝ) ≤ 2)) (pow_nonneg (show 0 ≤ τ i from ht) a))
  exact le_of_eq (by ring)

#print axioms XuGap.SeaLocal.uniform_records

end XuGap.SeaLocal
