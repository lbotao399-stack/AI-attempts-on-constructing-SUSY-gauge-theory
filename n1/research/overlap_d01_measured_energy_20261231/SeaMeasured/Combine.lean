import SeaMeasured.Price

/-! A finite price list can be combined using history-dependent complex amplitudes. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMeasured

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
variable (r : FixedRegulator) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable (U : Ω → r.gaugeConfig) {ι : Type*} (I : Finset ι)
variable (F : ι → Ω → Row r.geometry.n) (z : ι → ℝ)
variable {f h : Ω → Row r.geometry.n} {t y : ℝ}
variable (law : MeasurePreserving U μ (linkMeasure r.geometry.n))
variable (P : ι → ℝ) {D H η : ℝ}
theorem sum_price (h : ∀ i ∈ I, Price r μ U t (F i) (P i)) :
    Integrable (fun w => ∑ i ∈ I, SeaChiral.cost r U t (F i) w) μ ∧
    (∫ w, ∑ i ∈ I, SeaChiral.cost r U t (F i) w ∂μ) ≤ (∑ i ∈ I, P i) * SeaZero.volume r t := by
  refine ⟨integrable_finset_sum I (fun i hi => (h i hi).finite),?_⟩
  rw [integral_finset_sum I (fun i hi => (h i hi).finite),Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => (h i hi).bound

omit [MeasurableSpace Ω] in
theorem mix_norm (ht : 0 < t) (hu : t ≤ 1) (w : Ω) (c : ι → ℂ) (hq : ∑ i ∈ I, ‖c i‖^2 ≤ D) :
    energy r t (synthesis I (fun i => F i w) c) (U w) ≤
    D * ∑ i ∈ I, SeaChiral.cost r U t (F i) w := by
  let v := fun i => act (star (center (U w) t)) (dual (F i w))
  have e : ‖∑ i ∈ I, star (c i) • v i‖^2 ≤ D * ∑ i ∈ I, ‖v i‖^2 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    simp only [norm_smul,norm_star]
    exact (Finset.sum_mul_sq_le_sq_mul_sq I (fun i => ‖c i‖) (fun i => ‖v i‖)).trans
      (mul_le_mul_of_nonneg_right hq (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  simp only [SeaChiral.cost,energy,work,dual_sum,map_sum,map_smul,← Finset.mul_sum]
  rw [mul_left_comm D]
  exact mul_le_mul_of_nonneg_left e (density_nn r _ ht hu)

#print axioms XuGap.SeaMeasured.sum_price
#print axioms XuGap.SeaMeasured.mix_norm

end XuGap.SeaMeasured
