import SeaIsotropy.Rate

/-! A scalar estimate common to all row families with squared mass at most a prescribed polynomial. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaIsotropy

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
variable {D : ℝ} (hD : 0 < D) {p b : ℕ} {τ K w : ℕ → ℝ}
    (r : ℕ → FixedRegulator) (period : ∀ᶠ i in atTop, periodOf (r i) = D)
    (growth : Tendsto τ atTop atTop)
    (costs : ∀ᶠ i in atTop, 0 ≤ K i ∧ K i ≤ (τ i)^p ∧ w i ≤ Real.exp (-2*τ i))
    (source : ∀ᶠ i in atTop, probeMass (r i) (τ i) ≤ 1 ∧
      Budget (r i) (probeMass (r i) (τ i)) (costAt (K i) (w i) (τ i)))

include hD period growth costs

theorem scalar_rapid (b a : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, 0 < τ i ∧
    (τ i)^a * ((τ i)^b * costAt (K i) (w i) (τ i) /
      (Real.sqrt 6 * ((r i).geometry.n:ℝ)^2 * probeMass (r i) (τ i))) < ε := by
  have lim : Tendsto (fun i => ((τ i)^(a+b+p) * Real.exp (-τ i)) / D^2) atTop (𝓝 0) := by
    simpa only [Function.comp_def,zero_div] using
      (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (a+b+p)).comp growth).div_const (D^2))
  filter_upwards [period,costs,growth.eventually (eventually_gt_atTop 0),
    lim.eventually (gt_mem_nhds he)] with i hi hK ht hi'
  have t : 0 < τ i := ht
  refine ⟨t,?_⟩
  have q := cash (r i) hK.1 hK.2.2 (pow_pos t b)
  rw [hi] at q
  apply lt_of_le_of_lt _ (show (τ i)^(a+b+p) * Real.exp (-τ i) / D^2 < ε from hi')
  apply (mul_le_mul_of_nonneg_left q (pow_nonneg t.le a)).trans
  rw [pow_add,pow_add,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_pos_of_pos hD).le
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK.2.1 (by positivity))
    (Real.exp_pos _).le

#print axioms XuGap.SeaIsotropy.scalar_rapid

end XuGap.SeaIsotropy
