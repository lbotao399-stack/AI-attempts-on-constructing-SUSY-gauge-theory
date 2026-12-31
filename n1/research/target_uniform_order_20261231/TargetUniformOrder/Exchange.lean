import TargetUniformOrder.Physical

/-! Fubini with an integrable density and a Schwartz transform on the chosen frequency space. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open FourierTransform
variable {k : ℕ}

theorem exchange {D : Sites k → ℂ} (hD : Integrable D)
    (g : TestSpace (Frequency k)) :
    (∫ ξ : Frequency k, continuum D ξ * g ξ) =
      ∫ y : Sites k, D y * ∫ ξ : Frequency k, wave ((chart (Sites k)).symm y) ξ * g ξ := by
  let e := (chart (Sites k)).symm
  let F := fun ξ : Frequency k => fun y : Sites k => D y * wave (e y) ξ * g ξ
  have hw : Continuous (fun z : Frequency k × Sites k => wave (e z.2) z.1) := by
    unfold wave
    fun_prop
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
    apply (g.integrable.norm.mul_prod hD.norm).mono'
    · exact (hD.aestronglyMeasurable.comp_snd.mul hw.aestronglyMeasurable).mul
        g.continuous.aestronglyMeasurable.comp_fst
    · filter_upwards with z
      simp only [Function.uncurry,F,norm_mul,wave_norm,mul_one,mul_comm,le_refl]
  calc
    _ = ∫ ξ, ∫ y, F ξ y := by
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only [F,continuum,e]
      rw [integral_mul_const]
    _ = ∫ y, ∫ ξ, F ξ y := integral_integral_swap hi
    _ = _ := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [F,mul_assoc,integral_const_mul,e]

theorem continuum_read {D : Sites k → ℂ} (hD : Integrable D)
    (f : TestSpace (Sites k)) :
    (∫ ξ, continuum D ξ * transformed (chart (Sites k)) f ξ) = ∫ y, D y * f y := by
  rw [exchange hD]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (chart (Sites k)) f
  change D y * (∫ ξ, wave ((chart (Sites k)).symm y) ξ * (𝓕 g) ξ) = D y * f y
  rw [inversion]
  change D y * f (chart (Sites k) ((chart (Sites k)).symm y)) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

end
end TargetReconstruction.UniformOrder
