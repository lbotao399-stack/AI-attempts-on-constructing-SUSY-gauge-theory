import ChargeLimit.TubeOpen

/-! With spatial coordinates real, complex times are obtained by
the same disk chart as for smeared words, now with arbitrary strictly
ordered imaginary parts. -/
noncomputable section
open Paper Filter Complex
open scoped Real Topology
namespace ChargeLimit.Ordered
variable {k : ℕ}

def times (z : ComplexPoints k) (s : ℂ) : ComplexPoints k :=
  fun i μ => if μ = 3 then (z i μ).im * I + s * (z i μ).re else z i μ

lemma times_end (z : ComplexPoints k) : times z 1 = z := by
  funext i μ
  unfold times
  split
  · rw [one_mul,add_comm,re_add_im]
  · rfl

def euclideanNode (z : ComplexPoints k) (c : ℝ) (n : ℕ) : Points k :=
  fun i => WithLp.toLp 2 fun μ =>
    if μ = 3 then -((z i μ).im + rate c n * (z i μ).re) else (z i μ).re

lemma at_euclidean {z : ComplexPoints k} (hs : SpaceReal z) (c : ℝ) (n : ℕ) :
    times z (chart c (node n)) = euclidean (euclideanNode z c n) := by
  funext i μ
  rw [times,euclidean,chart_node]
  by_cases hm : μ = 3
  · subst μ
    simp [euclideanNode]
    ring
  · rw [if_neg hm,if_neg hm]
    change _ = ((if μ = 3 then -((z i μ).im + rate c n * (z i μ).re)
      else (z i μ).re : ℝ) : ℂ)
    rw [if_neg hm]
    exact Complex.ext rfl (by simp [hs i μ hm])

lemma times_diff (z : ComplexPoints k) : Differentiable ℂ (times z) := by
  apply differentiable_pi.mpr
  intro i
  apply differentiable_pi.mpr
  intro μ
  by_cases hm : μ = 3
  · simp only [times,if_pos hm]
    fun_prop
  · simp only [times,if_neg hm]
    exact differentiable_const _

lemma times_tube {z : ComplexPoints k} {t : ℂ} (s : ℂ)
    (ht : times z t ∈ tube k) (hst : s.im = t.im) : times z s ∈ tube k := by
  have he (i : Fin k) (μ : Fin 4) : (times z s i μ).im = (times z t i μ).im := by
    by_cases hm : μ = 3 <;> simp [times,hm,hst]
  intro i j hij
  simp only [sub_im,he]
  simpa only [sub_im] using ht i j hij

lemma times_scale {z : ComplexPoints k} (hz : z ∈ tube k) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : ℂ, times z (chart c v) ∈ tube k := by
  have hn : times z ⁻¹' tube k ∈ 𝓝 (1:ℂ) :=
    ((tube_open k).preimage (times_diff z).continuous).mem_nhds (by
      change times z 1 ∈ tube k
      rwa [times_end])
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hn
  let c := ε/2/(2*π)
  have h : 0 < c := by unfold c; positivity
  refine ⟨c,h,fun v => times_tube _ (t:=1+(chart c v).im*I) (he ?_) (by simp)⟩
  rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,norm_real,Real.norm_eq_abs,norm_I,
    mul_one]
  apply (chart_bound h v).trans_lt
  rw [show c * (2*π) = ε/2 from div_mul_cancel₀ _ (by positivity)]
  exact half_lt_self hε

end ChargeLimit.Ordered
