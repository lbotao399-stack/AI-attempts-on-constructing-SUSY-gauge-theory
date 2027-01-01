import SeaFour.Average

/-! Divide the whole averaged word by its own positive partition function at each mass. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFour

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
variable (r : FixedRegulator) {t P : ℝ} (ht : 0 < t) (hu : t ≤ 1)
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → ℝ) (v : Ω → ℝ → ℂ)

def observed (m : ℝ) := (∫ w, v w m ∂μ) / (SeaZero.volume r m:ℂ)

include ht hu in
theorem normalized (h : ∀ w, PathBound t (3*A w) 7 (v w)) (i : Integrable A μ)
    (j : ∀ x ∈ Set.Icc 0 t, AEStronglyMeasurable (fun w => v w x) μ)
    (a : (∫ w, A w ∂μ) / SeaZero.volume r 0 ≤ P) :
    PathBound t (3*P) 8 (observed r μ v) := by
  have d := path_integral μ A v h i j (by norm_num)
  have k := volume_pos r
  have y : ‖((SeaZero.volume r 0:ℂ)⁻¹)‖ ≤ (SeaZero.volume r 0)⁻¹ := by
    rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg k.le]
  have u := prod_path (multiplier _ y t) (prod_path (tune_path r ht hu) d)
  rw [one_mul,zero_add,show (1:ℝ)+7 = 8 by norm_num] at u
  have c : (SeaZero.volume r 0)⁻¹ * (3 * ∫ w, A w ∂μ) ≤ 3*P := by
    rw [mul_left_comm,← div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left a (by norm_num)
  refine extend_path (A:=3*P) (f:=fun m => ((SeaZero.volume r 0:ℂ)⁻¹) *
    ((factorAt r m:ℂ) * ∫ w, v w m ∂μ))
    ⟨u.nn.trans c,u.cost,fun _ p => (u.size _ p).trans c,fun n q s z w =>
      (u.walk n q s z w).trans (mul_le_mul_of_nonneg_left c u.cost)⟩ ?_
  intro m _
  have z : (SeaZero.volume r 0:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr k.ne'
  simp only [observed,SeaChiral.factorAt,Complex.ofReal_div]
  rw [← mul_assoc,← mul_div_assoc,inv_mul_cancel₀ z]
  ring

#print axioms XuGap.SeaFour.observed
#print axioms XuGap.SeaFour.normalized

end XuGap.SeaFour
