import SeaFour.Words

/-! Variation of integrated values with only fixed-mass measurability. -/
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
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable {t C : ℝ} (A : Ω → ℝ) (v : Ω → ℝ → ℂ)
variable (h : ∀ w, PathBound t (3*A w) C (v w)) (i : Integrable A μ)
variable (j : ∀ x ∈ Set.Icc 0 t, AEStronglyMeasurable (fun w => v w x) μ)
include h i j

theorem path_finite {x : ℝ} (e : x ∈ Set.Icc 0 t) :
    Integrable (fun w => v w x) μ :=
  (i.const_mul (3:ℝ)).mono' (j x e) (Eventually.of_forall fun w => (h w).size x e)

theorem path_integral (hc : 0 ≤ C) :
    PathBound t (3 * ∫ w, A w ∂μ) C (fun m => ∫ w, v w m ∂μ) := by
  have a := i.const_mul (3:ℝ)
  rw [← integral_const_mul]
  refine ⟨integral_nonneg fun w => (h w).nn,hc,?_,?_⟩
  · intro m p
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono (path_finite μ A v h i j p).norm a fun w => (h w).size _ p)
  intro n q s u z
  have k (b : ℕ) (p : b ≤ n) : Integrable (fun w => v w (q b)) μ :=
    path_finite μ A v h i j ⟨u.trans (s (Nat.zero_le _)),(s p).trans z⟩
  have y (b : ℕ) (p : b ∈ Finset.range n) :
      Integrable (fun w => ‖v w (q (b+1))-v w (q b)‖) μ :=
    ((k _ (Finset.mem_range.mp p)).sub (k _ (Finset.mem_range.mp p).le)).norm
  rw [← integral_const_mul]
  refine le_trans ?_ (integral_mono (integrable_finset_sum _ y) (a.const_mul C)
    (fun w => (h w).walk n q s u z))
  rw [integral_finset_sum _ y]
  apply Finset.sum_le_sum
  intro b p
  have d := Finset.mem_range.mp p
  rw [← integral_sub (k (b+1) d) (k b d.le)]
  exact norm_integral_le_integral_norm _

#print axioms XuGap.SeaFour.path_finite
#print axioms XuGap.SeaFour.path_integral

end XuGap.SeaFour
