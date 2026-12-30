import VacuumStress.Native

/-! The measured FZ stress depends linearly on the reciprocal real coefficient. The formula includes the zero value. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.Calibration

set_option maxHeartbeats 600000

open XuGap.VacuumStress

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {S : Superalgebra D}
    {V τ : Type} [AddCommGroup V] [Module ℂ V] (F : PointMultiplet S V τ)

open NativeSchwartz

theorem pair_scale (l : ℝ) (x y : SpinSlot) :
    currentStress F l⁻¹ x y = (l : ℂ) • currentStress F 1 x y := by
  simp only [currentStress,Complex.ofReal_inv,Complex.ofReal_one,mul_one,
    mul_inv_rev,inv_inv,smul_smul]

theorem stress_scale (l : ℝ) (x y : SpinSlot) :
    fzStress F l⁻¹ x y = (l : ℂ) • fzStress F 1 x y := by
  simp only [fzStress,traceCorrection,pair_scale]
  rw [smul_add (l:ℂ),smul_comm (l:ℂ) (spinMetric x y)]
  simp only [smul_neg,smul_sub,smul_add]

theorem upper_scale (l : ℝ) (j k : HookIdx) :
    upperStress (fzStress F l⁻¹) j k = (l:ℂ) • upperStress (fzStress F 1) j k := by
  let L : V →ₗ[ℂ] V := (l:ℂ) • LinearMap.id
  have h (i : Fin 4) (v : SpinSlot → V) :
      (l:ℂ) • pauliRead i v = pauliRead i (fun x => (l:ℂ) • v x) :=
    pauliRead_map L i v
  unfold upperStress readTwo
  rw [smul_comm (l:ℂ),h]
  simp only [h,stress_scale,show fzStress F l⁻¹ =
    (fun x y => (l : ℂ) • fzStress F 1 x y) from funext fun x => funext fun y =>
      stress_scale F l x y]

theorem stress_zero (x y : SpinSlot) : fzStress F 0 x y = 0 := by
  simpa using stress_scale F 0 x y

#print axioms XuGap.Calibration.pair_scale
#print axioms XuGap.Calibration.stress_scale
#print axioms XuGap.Calibration.upper_scale
#print axioms XuGap.Calibration.stress_zero

end XuGap.Calibration
