import ChargeLimit.HeatPoint

/-! The point operator recovers the original smeared datum. Exchange
the point probe with the test, then pass to the norm limit on both
sides. The result is independent of the strictly positive split. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat
open Ordered Tubes
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

namespace Smeared
variable {K : Flow E} (A : Smeared K) {e R r s : ℝ} {f g : Profile}

variable [CompleteSpace E]

def atPoint (e : ℝ) (x : Three) := K.sand (e/2) x (A.point (e/2))

omit [CompleteSpace E] in
lemma atPoint_continuous (he : Scale e) : Continuous (A.atPoint e) :=
  K.sand_spatial he.half.1 _

lemma atPoint_zero (he : Scale e) : A.atPoint e 0 = A.point e := by
  have h := A.compatibility he.half.1 he.half.1 ((add_halves e).le.trans he.2)
  rw [add_halves] at h
  exact h.symm

lemma translated_limit (he : 0 < e) (hs : 0 < s) (ht : e+s ≤ 1) (x : Three) :
    Tendsto (fun r => A.read (e+s) (translate x (mollifier r))) (𝓝[>] 0)
      (𝓝 (K.sand s x (A.point e))) := by
  refine (((K.sand_continuous s x).tendsto _).comp (A.limit ⟨he,by linarith⟩)).congr' ?_
  filter_upwards [eventually_scale] with r hr
  exact (A.move e s he hs ht _ (mollifier_compact hr.1) x).symm

theorem atPoint_split (he : 0 < e) (hs : 0 < s) (ht : e+s ≤ 1) (x : Three) :
    A.atPoint (e+s) x = K.sand s x (A.point e) := by
  have hh := half_pos (add_pos he hs)
  have h := A.translated_limit hh hh ((add_halves (e+s)).le.trans ht) x
  rw [add_halves] at h
  exact tendsto_nhds_unique h (A.translated_limit he hs ht x)

omit [CompleteSpace E] in
lemma integral_continuous (K : Flow E) (hs : 0 < s) (hf : HasCompactSupport (⇑f)) :
    Continuous fun M => ∫ x, f x • K.sand s x M := by
  rw [continuous_iff_continuousAt]
  intro M
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have ht := (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_id (x:=𝓝 M))).const_mul
    (∫ x, ‖f x‖)
  rw [mul_zero] at ht
  refine squeeze_zero (fun _ => norm_nonneg _) (fun U => ?_) ht
  dsimp only [id]
  rw [← integral_sub (compact_smearing hf (K.sand_spatial hs U))
    (compact_smearing hf (K.sand_spatial hs M)),← integral_mul_const]
  refine norm_integral_le_of_norm_le (f.integrable.norm.mul_const _) ?_
  filter_upwards with x
  rw [← smul_sub,norm_smul]
  exact mul_le_mul_of_nonneg_left (K.sand_diff hs x U M) (norm_nonneg _)

theorem resmear (he : Scale e) (hf : HasCompactSupport (⇑f)) :
    A.read e f = ∫ x, f x • A.atPoint e x := by
  have h1 := mean_limit (A.translated he hf)
  rw [translate_zero] at h1
  have h2 := ((integral_continuous K he.half.1 hf).tendsto _).comp (A.limit he.half)
  refine tendsto_nhds_unique_of_eventuallyEq h1 h2 ?_
  filter_upwards [eventually_scale] with r hr
  refine (A.exchange he hf (mollifier_compact hr.1)).trans ?_
  exact integral_congr_ae (Eventually.of_forall fun x =>
    congrArg (fun M => f x • M) (A.split he (mollifier_compact hr.1) x))

theorem atPoint_unique (he : Scale e) {P : Three → EndOp E} (hc : Continuous P)
    (hp : ∀ f : Profile, HasCompactSupport (⇑f) → A.read e f = ∫ x, f x • P x) :
    A.point e = P 0 := by
  refine tendsto_nhds_unique_of_eventuallyEq (A.limit he) (mean_limit hc) ?_
  filter_upwards [eventually_scale] with r hr
  exact hp _ (mollifier_compact hr.1)

end Smeared
end ChargeLimit.Heat
