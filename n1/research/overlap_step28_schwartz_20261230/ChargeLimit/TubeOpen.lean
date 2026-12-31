import ChargeLimit.Slice

/-! Moving from arbitrary tube points to real spatial coordinates.
No estimates at the tube boundary are used here. -/
noncomputable section
open Paper Filter Complex
open scoped Topology
namespace ChargeLimit.Ordered

variable {k : ℕ}

lemma tube_open (k : ℕ) : IsOpen (tube k) := by
  have ht (i j : Fin k) :
      IsOpen {z : ComplexPoints k | (z i 3 - z j 3).im < 0 ∧
        0 < lorentzForm (fun μ => (z i μ-z j μ).im) (fun μ => (z i μ-z j μ).im)} := by
    simp only [Set.setOf_and]
    unfold lorentzForm
    exact (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt continuous_const (by fun_prop))
  simp only [tube,Set.setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => ht i j

def SpaceReal (z : ComplexPoints k) := ∀ i μ, μ ≠ 3 → (z i μ).im = 0

def line (z : ComplexPoints k) (s : ℂ) : ComplexPoints k := fun i μ =>
  if μ = 3 then z i μ else ((z i μ).re : ℂ) + s * (z i μ).im

lemma line_end (z : ComplexPoints k) : line z I = z := by
  funext i μ
  unfold line
  split
  · rfl
  · rw [mul_comm,re_add_im]

lemma line_real (z : ComplexPoints k) (r : ℝ) : SpaceReal (line z r) := by
  intro i μ hμ
  simp [line,hμ]

lemma line_diff (z : ComplexPoints k) : Differentiable ℂ (line z) := by
  apply differentiable_pi.mpr
  intro i
  apply differentiable_pi.mpr
  intro μ
  by_cases hm : μ = 3
  · simp only [line,if_pos hm]
    exact differentiable_const _
  · simp only [line,if_neg hm]
    fun_prop

lemma line_mono {z : ComplexPoints k} {s t : ℂ} (ht : line z t ∈ tube k)
    (h : |s.im| ≤ |t.im|) : line z s ∈ tube k := by
  intro i j hij
  obtain ⟨hi,hj⟩ := ht i j hij
  refine ⟨by simpa [line] using hi,hj.trans_le ?_⟩
  apply Finset.sum_le_sum
  intro μ _
  by_cases hm : μ = 3
  · simp [line,hm]
  · simp only [line,if_neg hm,metric,sub_im,add_im,mul_im,ofReal_re,ofReal_im,
      mul_zero,zero_add,neg_mul,one_mul,← sq,neg_le_neg_iff,← mul_sub,mul_pow]
    have hs : s.im ^ 2 ≤ t.im ^ 2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) h 2
    exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)

lemma line_radius {z : ComplexPoints k} (hz : z ∈ tube k) :
    ∃ r : ℝ, 1 < r ∧ ∀ v : ℂ, ‖v‖ < 1 → line z (r*v) ∈ tube k := by
  have hc : Continuous (fun r : ℝ => line z (r*I)) :=
    (line_diff z).continuous.comp (by fun_prop)
  have hn : ∀ᶠ r : ℝ in 𝓝[>] 1, line z (r*I) ∈ tube k :=
    (hc.continuousWithinAt.eventually ((tube_open k).eventually_mem
      (by simp [line_end,hz])))
  obtain ⟨r,hr,h⟩ := ((eventually_mem_nhdsWithin).and hn).exists
  refine ⟨r,hr,fun v hv => line_mono h ?_⟩
  simp only [mul_im,ofReal_re,ofReal_im,I_im,I_re,zero_mul,add_zero,mul_one,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) ((abs_im_le_norm v).trans hv.le)

end ChargeLimit.Ordered
