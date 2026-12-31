import SeaTrim.BaseCost

/-! Use a common conull event for all masses and meshes. Individual readings need only be measurable at each mass. -/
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
variable (r : FixedRegulator) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable {t C Z M : ℝ} (ht : 0 < t) (hu : t ≤ 1)
variable (A : Ω → ℝ) (v : Ω → ℝ → ℂ)
variable (i : Integrable A μ) (c : 0 ≤ C) (h : ∀ᵐ w ∂μ, PathBound t (A w) C (v w))
variable (j : ∀ x ∈ Set.Icc 0 t, AEStronglyMeasurable (fun w => v w x) μ)

include i c h j in
theorem almost_fixed (z : 0 < Z) (m : (∫ w, A w ∂μ) ≤ M*Z) :
    PathBound t M C (fun x => (∫ w, v w x ∂μ) / (Z:ℂ)) := by
  let ok (w : Ω) := PathBound t (A w) C (v w)
  let a (w : Ω) := if ok w then A w else 0
  let u (w : Ω) := if ok w then v w else 0
  have ae : A =ᵐ[μ] a := h.mono fun _ e => (if_pos e).symm
  have eqv (x : ℝ) : (fun w => v w x) =ᵐ[μ] (fun w => u w x) :=
    h.mono fun w e => by simp only [u,if_pos (show ok w from e)]
  have good (w : Ω) : PathBound t (a w) C (u w) := by
    by_cases q : ok w
    · simpa only [a,u,if_pos q] using (show PathBound t (A w) C (v w) from q)
    simp only [a,u,if_neg q]
    exact blank le_rfl c (fun _ => rfl)
  have b := SeaRoster.fixed μ a u (i.congr ae) c good
    (fun x hx => (j x hx).congr (eqv x)) z ((integral_congr_ae ae).symm.le.trans m)
  exact extend_path b fun x _ => congrArg (· / (Z:ℂ)) (integral_congr_ae (eqv x)).symm

include ht hu i c h j in
theorem almost_varying (m : (∫ w, A w ∂μ) ≤ M * SeaZero.volume r 0) :
    PathBound t M (1+C) (SeaFour.observed r μ v) := by
  have z := volume_pos r
  have w := prod_path (tune_path r ht hu) (almost_fixed μ A v i c h j z m)
  rw [one_mul] at w
  apply extend_path w
  intro x _
  have r0 : (SeaZero.volume r 0:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z.ne'
  simp only [SeaFour.observed,SeaChiral.factorAt,Complex.ofReal_div]
  rw [div_mul_div_comm,mul_comm (SeaZero.volume r x:ℂ),mul_div_mul_left _ _ r0]

#print axioms XuGap.SeaTrim.almost_fixed
#print axioms XuGap.SeaTrim.almost_varying

end XuGap.SeaTrim
