import ChargeLimit.ReflectedWave

/-! One fixed cutoff for the future cone of a single momentum.
A negative Euclidean time gives exponential decay everywhere on
its support, uniformly on every compact negative-time slab. -/
noncomputable section
open Paper Real Filter
open scoped Topology InnerProductSpace ContDiff
namespace ChargeLimit.Tubes
open Physical

def coneFilter : X → ℂ := cutoff (tick 1) (1/2)

lemma coneFilter_growth : Function.HasTemperateGrowth coneFilter := cutoff_growth _ _

lemma time_projection (ξ : X) : ⟪tick 1,ξ⟫_ℝ = ξ 3 := by
  have he : spacePart (tick 1) = 0 := by ext i; exact tick_space _ _
  rw [split_inner,he,inner_zero_left,tick_time,one_mul,zero_add]

lemma coneFilter_near {ξ : X} (hξ : weakFuture ξ) : ∀ᶠ p in 𝓝 ξ, coneFilter p = 1 := by
  apply cutoff_near (by norm_num : (0:ℝ) ≤ 1/2)
  rw [time_projection]
  have he := split_inner ξ ξ
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
  have hb : ‖ξ‖ ≤ 2 * ξ 3 := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) hξ.1)).mp
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hξ.bound 2]
  linarith

lemma coneFilter_zero : coneFilter 0 = 1 :=
  (coneFilter_near (show weakFuture 0 from (zero_allowed 1).2)).self_of_nhds

lemma coneFilter_bound {p : X} (hp : p ∈ tsupport coneFilter) : ‖p‖ ≤ 5 + 2 * p 3 := by
  have h := cutoff_support (y:=tick 1) (by norm_num : (0:ℝ) ≤ 1/2) hp
  rw [time_projection] at h
  linarith

def phaseForm (x : X) : X →L[ℝ] ℂ :=
  (2*π*Complex.I) • ∑ μ : Fin 4, (if μ = 3 then -Complex.I*(x 3:ℂ) else (x μ:ℂ)) •
    (Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin 4 => ℝ) μ))

lemma phaseForm_apply (x p : X) : phaseForm x p = singlePhase x p := by
  simp only [phaseForm,smul_apply,sum_apply,smul_eq_mul]
  rfl

lemma phaseForm_continuous : Continuous phaseForm := by
  have h (μ : Fin 4) : Continuous (fun x : X =>
      if μ = 3 then -Complex.I*(x 3:ℂ) else (x μ:ℂ)) := by
    by_cases hm : μ = 3 <;> simp only [hm,if_true,if_false] <;> fun_prop
  unfold phaseForm
  fun_prop

def height (x : X) : ℝ := -(2*π*x 3)

lemma height_positive {x : X} (hx : x 3 < 0) : 0 < height x :=
  neg_pos.mpr (mul_neg_of_pos_of_neg (by positivity) hx)

lemma cone_damped {x : X} {b B : ℝ} (hb : 0 < b) (hl : b ≤ height x) (hu : height x ≤ B) :
    Damped coneFilter (phaseForm x) (5*B/2) (b/2) := by
  intro p hp
  rw [phaseForm_apply,singlePhase_re]
  have he : 2*π*(x 3*p 3) = -(height x * p 3) := by unfold height; ring
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_left (coneFilter_bound hp) (hb.le.trans hl),
    mul_le_mul_of_nonneg_right hl (norm_nonneg p)]

end ChargeLimit.Tubes
