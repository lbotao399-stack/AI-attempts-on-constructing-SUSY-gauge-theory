import ChargeLimit.FlowCharacter

/-! Subexponential growth and dyadic log convexity imply the
contractive bound with constant exactly one. -/
noncomputable section
open Paper Filter MeasureTheory Set Complex WeakDual
open scoped Topology InnerProductSpace SchwartzMap FourierTransform ContDiff
namespace ChargeLimit.Heat
open Spectral
open Topology

namespace Doubling

lemma bounded {f : ℝ → ℝ} {B : ℝ} (hb : 0 ≤ B) (hf : ∀ t, 0 < t → 0 ≤ f t)
    (hu : ∃ M, ∀ t, 0 < t → f t ≤ M)
    (hd : ∀ t, 0 < t → f t ^ 2 ≤ B * f (t+t)) : ∀ t, 0 < t → f t ≤ B := by
  let U := f '' Ioi 0
  obtain ⟨M,hM⟩ := hu
  have hx : U.Nonempty := ⟨f 1,mem_image_of_mem f (mem_Ioi.mpr (show (0:ℝ)<1 by norm_num))⟩
  have hm : BddAbove U := ⟨M,by rintro _ ⟨t,ht,rfl⟩; exact hM t ht⟩
  have he (t) (ht : 0 < t) : f t ≤ sSup U := le_csSup hm (mem_image_of_mem f ht)
  have hn := (hf 1 one_pos).trans (he 1 one_pos)
  have hl : sSup U ≤ Real.sqrt (B * sSup U) := by
    apply csSup_le hx
    rintro _ ⟨t,ht,rfl⟩
    apply Real.le_sqrt_of_sq_le
    exact (hd _ ht).trans (mul_le_mul_of_nonneg_left (he _ (add_pos ht ht)) hb)
  have hh := pow_le_pow_left₀ hn hl 2
  rw [Real.sq_sqrt (by positivity)] at hh
  intro t ht
  exact (he t ht).trans (by nlinarith)

theorem contract {f : ℝ → ℝ} {B : ℝ} (hb : 0 ≤ B) (hf : ∀ t, 0 < t → 0 ≤ f t)
    (hu : ∀ c : ℝ, 0 < c → ∃ M, ∀ t, 0 < t → f t ≤ M * Real.exp (c*t))
    (hd : ∀ t, 0 < t → f t ^ 2 ≤ B * f (t+t)) : ∀ t, 0 < t → f t ≤ B := by
  intro t ht
  have he : Continuous (fun c => f t * Real.exp (-(c*t))) := by fun_prop
  have hh : Tendsto (fun c => f t * Real.exp (-(c*t))) (𝓝[>] 0) (𝓝 (f t)) := by
    simpa [ContinuousWithinAt] using he.continuousWithinAt (x:=0) (s:=Ioi 0)
  apply le_of_tendsto hh
  filter_upwards [eventually_mem_nhdsWithin] with c hc
  obtain ⟨M,hM⟩ := hu c hc
  refine bounded (f:=fun s => f s * Real.exp (-(c*s))) hb
    (fun s hs => mul_nonneg (hf s hs) (Real.exp_pos _).le) ⟨M,?_⟩ ?_ t ht
  · intro s hs
    rw [Real.exp_neg,← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr (hM _ hs)
  intro s hs
  rw [mul_pow,mul_add,neg_add,Real.exp_add,← pow_two,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hd s hs) (sq_nonneg _)

end Doubling
end ChargeLimit.Heat
