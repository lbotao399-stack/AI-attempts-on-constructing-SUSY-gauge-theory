import Mathlib
import MassGapBootstrap

/-!
# Removing the time smear on both energy cutoffs

On a bounded band, averaging against a sufficiently short smooth
probability density differs from the identity by at most one half
in operator norm. This avoids a distributional division in time.
-/

noncomputable section

open MeasureTheory Real Filter

namespace XuGap

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : ContDiffBump (0 : ℝ))

def timeAverage (T : ℝ → F →L[ℂ] F) : F →L[ℂ] F :=
  ∫ t, f.normed volume t • T t

theorem timeAverage_integrable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {T : ℝ → G} (hc : Continuous T) :
    Integrable (fun t => f.normed volume t • T t) :=
  (f.continuous_normed.smul hc).integrable_of_hasCompactSupport
    (f.hasCompactSupport_normed.smul_right)

theorem timeAverage_apply {T : ℝ → F →L[ℂ] F} (hc : Continuous T) (B : F) :
    timeAverage f T B = ∫ t, f.normed volume t • T t B := by
  rw [timeAverage, ContinuousLinearMap.integral_apply (timeAverage_integrable f hc)]
  rfl

theorem timeAverage_removal [CompleteSpace F] {T : ℝ → F →L[ℂ] F}
    (hc : Continuous T) (B : F)
    (h : ∀ t : ℝ, ‖t‖ ≤ f.rOut → ‖B - T t B‖ ≤ ‖B‖/2) :
    ‖B‖ ≤ 2 * ‖timeAverage f T B‖ := by
  have he : B - timeAverage f T B =
      ∫ t, f.normed volume t • (B - T t B) := by
    simp_rw [smul_sub]
    rw [integral_sub (timeAverage_integrable f continuous_const)
        (timeAverage_integrable f (hc.clm_apply continuous_const)),
      f.integral_normed_smul, timeAverage_apply f hc]
  have hb : ‖B - timeAverage f T B‖ ≤ ‖B‖/2 := by
    rw [he]
    have hi := f.integrable_normed (μ := volume)
    have hw : (∫ t, f.normed volume t * (‖B‖/2)) = ‖B‖/2 := by
      rw [integral_mul_const, f.integral_normed, one_mul]
    refine (norm_integral_le_of_norm_le (hi.mul_const (‖B‖/2)) ?_).trans_eq hw
    filter_upwards with t
    by_cases ht : f.normed volume t = 0
    · simp [ht]
    have hs : t ∈ Function.support (f.normed volume) := ht
    rw [f.support_normed_eq, Metric.mem_ball, dist_zero_right] at hs
    rw [norm_smul, Real.norm_of_nonneg (f.nonneg_normed _)]
    exact mul_le_mul_of_nonneg_left (h t hs.le) (f.nonneg_normed _)
  linarith [norm_sub_norm_le B (timeAverage f T B)]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {L : ℝ}

/-- The two signs of time translation may use different generators. -/
structure BandFlow (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (L : ℝ) where
  U : ℝ → H →L[ℂ] H
  G : H →L[ℂ] H
  initial : U 0 = 1
  generator : ‖G‖ ≤ L
  contract : ∀ t, ‖U t‖ ≤ 1
  derivative : ∀ t, HasDerivAt U (G * U t) t

theorem BandFlow.cont (u : BandFlow H L) : Continuous u.U :=
  continuous_iff_continuousAt.mpr fun t => (u.derivative t).continuousAt

theorem BandFlow.distance (u : BandFlow H L) (t : ℝ) :
    ‖u.U t - 1‖ ≤ L * ‖t‖ := by
  have hd (s : ℝ) : ‖u.G * u.U s‖ ≤ L :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right
      (norm_nonneg _) (u.contract s)).trans u.generator)
  have he := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := u.U) (f' := fun s => u.G * u.U s)
    (fun s _ => (u.derivative s).hasDerivWithinAt) (fun s _ => hd s)
    (Set.mem_univ 0) (Set.mem_univ t)
  rwa [u.initial,sub_zero] at he

def bandConjugation (u v : BandFlow H L) (t : ℝ) :
    (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
  ContinuousLinearMap.mulLeftRight ℂ _ (u.U t) (v.U t)

theorem bandConjugation_cont (u v : BandFlow H L) : Continuous (bandConjugation u v) :=
  ((ContinuousLinearMap.mulLeftRight ℂ (H →L[ℂ] H)).continuous.comp u.cont).clm_apply v.cont

theorem bandConjugation_error (u v : BandFlow H L) (B : H →L[ℂ] H) (t : ℝ) :
    ‖B - bandConjugation u v t B‖ ≤ 2 * L * ‖t‖ * ‖B‖ := by
  have he : B - bandConjugation u v t B =
      - ((u.U t - 1) * B * v.U t + B * (v.U t - 1)) := by
    rw [bandConjugation,ContinuousLinearMap.mulLeftRight_apply,sub_mul,sub_mul,
      one_mul,mul_sub,mul_one]
    abel
  rw [he,norm_neg]
  refine (norm_add_le _ _).trans ?_
  have hu := (norm_mul_le ((u.U t - 1)*B) (v.U t)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (v.contract t)).trans ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (u.distance t) (norm_nonneg B))))
  have hv := (norm_mul_le B (v.U t - 1)).trans
    (mul_le_mul_of_nonneg_left (v.distance t) (norm_nonneg B))
  linarith

theorem undo_time_smear [CompleteSpace H] (u v : BandFlow H L) (hs : 4*L*f.rOut ≤ 1)
    (B : H →L[ℂ] H) : ‖B‖ ≤ 2 * ‖timeAverage f (bandConjugation u v) B‖ := by
  refine timeAverage_removal f (bandConjugation_cont u v) B (fun t ht =>
    (bandConjugation_error u v B t).trans ?_)
  have hl := (norm_nonneg _).trans u.generator
  have hp : 2*L*‖t‖ ≤ 1/2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right hp (norm_nonneg B)]

end XuGap
