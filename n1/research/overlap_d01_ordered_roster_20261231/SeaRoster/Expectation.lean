import SeaRoster.Uniform

/-! Integrate only the selected value. The dominating function is independent of the selection. -/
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
variable (r : FixedRegulator) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable {t C Z M : ℝ} (ht : 0 < t) (hu : t ≤ 1)
variable (A : Ω → ℝ) (v : Ω → ℝ → ℂ)
variable (i : Integrable A μ) (c : 0 ≤ C) (h : ∀ w, PathBound t (A w) C (v w))
variable (j : ∀ x ∈ Set.Icc 0 t, AEStronglyMeasurable (fun w => v w x) μ)
include i c h j in
theorem average :
    PathBound t (∫ w, A w ∂μ) C (fun x => ∫ w, v w x ∂μ) := by
  have s (w : Ω) : PathBound t (3*((1:ℝ)/3*A w)) C (v w) := by
    rw [show 3*((1:ℝ)/3*A w) = A w by ring]
    exact h w
  have z := path_integral μ _ v s (i.const_mul ((1:ℝ)/3)) j c
  rw [integral_const_mul,← mul_assoc,show (3:ℝ)*(1/3) = 1 by norm_num,one_mul] at z
  exact z

include i c h j in
theorem fixed (z : 0 < Z) (m : (∫ w, A w ∂μ) ≤ M*Z) :
    PathBound t M C (fun x => (∫ w, v w x ∂μ) / (Z:ℂ)) := by
  have k : ‖(Z:ℂ)⁻¹‖ ≤ Z⁻¹ := by rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg z.le]
  have p := prod_path (average μ A v i c h j) (multiplier _ k t)
  rw [add_zero,← div_eq_mul_inv] at p
  refine extend_path (inflate p ((div_le_iff₀ z).mpr m)) (fun x _ => ?_)
  rw [div_eq_mul_inv]

include ht hu i c h j in
theorem varying (m : (∫ w, A w ∂μ) ≤ M * SeaZero.volume r 0) :
    PathBound t M (1+C) (observed r μ v) := by
  have z := volume_pos r
  have w := prod_path (tune_path r ht hu) (fixed μ A v i c h j z m)
  rw [one_mul] at w
  apply extend_path w
  intro x _
  have r0 : (SeaZero.volume r 0:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z.ne'
  simp only [SeaFour.observed,SeaChiral.factorAt,Complex.ofReal_div]
  rw [div_mul_div_comm, mul_comm (SeaZero.volume r x:ℂ),mul_div_mul_left _ _ r0]

#print axioms XuGap.SeaRoster.average
#print axioms XuGap.SeaRoster.fixed
#print axioms XuGap.SeaRoster.varying

end XuGap.SeaRoster
