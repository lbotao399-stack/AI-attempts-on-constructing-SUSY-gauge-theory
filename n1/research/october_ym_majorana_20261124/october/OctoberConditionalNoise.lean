-- SPDX-License-Identifier: Apache-2.0
import YM.RG.Block

/-! Centering measured functions of a tagged October noise draw. -/
set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.RG YM.Lattice YM.Wilson MeasureTheory
open scoped BigOperators

variable {c f : Side} {G : Gauge} (S : StepData c f) (β : ℝ) (Q : Config G c)

private theorem noise_times_continuous (F : Config G c → ℝ) (hF : Continuous F) :
    Integrable (fun V => S.noise β Q V * F V) (prior G c) := by
  letI : IsProbabilityMeasure (prior G c) := by infer_instance
  letI : IsFiniteMeasure (prior G c) := by infer_instance
  letI : IsFiniteMeasureOnCompacts (prior G c) := ⟨fun _ _ => measure_lt_top _ _⟩
  have h : Continuous (fun V : Config G c => S.noise β Q V * F V) :=
    ((S.noise_cont β).comp (continuous_const.prodMk continuous_id)).mul hF
  exact h.integrable_of_hasCompactSupport (μ := prior G c) (HasCompactSupport.of_compactSpace _)

theorem tagged_noise_center (F : Config G c → ℝ) (hF : Continuous F) :
    let m := ∫ V, S.noise β Q V * F V ∂prior G c
    (∫ V, S.noise β Q V * (F V - m) ∂prior G c) = 0 := by
  dsimp only
  simp_rw [mul_sub]
  rw [integral_sub (noise_times_continuous S β Q F hF) ((S.noise_integrable β Q).mul_const _),
      integral_mul_const, S.noise_mass, one_mul, sub_self]

theorem tagged_noise_square (F : Config G c → ℝ) (hF : Continuous F) (d : ℝ) :
    let m := ∫ V, S.noise β Q V * F V ∂prior G c
    (∫ V, S.noise β Q V * (F V - d)^2 ∂prior G c) =
      (∫ V, S.noise β Q V * (F V - m)^2 ∂prior G c) + (m - d)^2 := by
  let m := ∫ V, S.noise β Q V * F V ∂prior G c
  change _ = (∫ V, S.noise β Q V * (F V - m)^2 ∂prior G c) + (m - d)^2
  have hs := noise_times_continuous S β Q (fun V => (F V - m)^2)
    ((hF.sub continuous_const).pow _)
  have hl := noise_times_continuous S β Q (fun V => F V - m) (hF.sub continuous_const)
  have h0 : (∫ V, S.noise β Q V * (F V - m) ∂prior G c) = 0 := tagged_noise_center S β Q F hF
  have split (V : Config G c) :
      S.noise β Q V * (F V - d)^2 =
        (S.noise β Q V * (F V - m)^2 + S.noise β Q V * (F V - m) * (2 * (m-d))) +
          S.noise β Q V * (m-d)^2 := by ring
  simp_rw [split]
  rw [integral_add (f := fun V => S.noise β Q V * (F V - m)^2 + S.noise β Q V * (F V - m) * (2 * (m-d))) (g := fun V => S.noise β Q V * (m-d)^2) (hs.add (hl.mul_const _)) ((S.noise_integrable β Q).mul_const _),
      integral_add hs (hl.mul_const _), integral_mul_const, integral_mul_const,
      h0, S.noise_mass]
  ring

/-- Earlier marks may have either sign and depend on the full fine configuration and the tags. -/
theorem tagged_past_orthogonal (U : Config G f) (A : S.Choices → ℝ)
    (F : S.Choices → Config G c → ℝ) (hF : ∀ t, Continuous (F t)) :
    (∑ t, A t * S.likelihood U t *
      ∫ V, S.noise β (S.prediction U t) V *
        (F t V - ∫ W, S.noise β (S.prediction U t) W * F t W ∂prior G c)
          ∂prior G c) = 0 := by
  simp only [tagged_noise_center S β _ _ (hF _), mul_zero, Finset.sum_const_zero]

#print axioms tagged_noise_center
#print axioms tagged_noise_square
#print axioms tagged_past_orthogonal
end OctoberRecovery
