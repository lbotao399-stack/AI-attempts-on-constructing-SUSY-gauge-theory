import TargetReconstruction.Rotation.WordLaw

/-! # Common limit of the symmetrized axis values -/

namespace TargetReconstruction.Rotation.Word
open Complex MeasureTheory Filter Topology Metric Paper
noncomputable section

variable {F : Space → ℂ} {χ : Fin 4 → ℝ} {R : ℝ} {i j : Fin 4}

def Law.mass (l : Law F χ R i) := ∫ q : Space, if q i = 0 then (1:ℝ) else 0 ∂l.m

lemma transverse {q : Space} (hq : q ∈ ConeAt i) (hj : j ≠ i) :
    q j ^ 2 ≤ q i ^ 2 :=
  le_trans (Finset.single_le_sum (f := fun k => q k ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)) hq.2

private lemma limLap {q : Space} (hq : 0 < q i) :
    Tendsto (fun r => lap R r i q) atTop (𝓝 0) := by
  have t : Tendsto (fun r : ℝ => r-R) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (b+R)] with x hx
    linarith
  apply Real.tendsto_exp_atBot.comp (f := fun r : ℝ => -(r-R)*q i)
  convert ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hq)).mpr t) using 1
  funext r
  ring

private lemma diag (l : Law F χ R i) (hj : j ≠ i) :
    Tendsto (fun r : ℝ => χ i * sumPair F (r • axis i) (r • axis j))
      atTop (𝓝 (l.mass:ℂ)) := by
  unfold Law.mass
  rw [← integral_complex_ofReal]
  refine Tendsto.congr' ?_ (tendsto_integral_filter_of_dominated_convergence
    (F := fun r => wave R r r i j) (fun _ => (1:ℝ)) ?_ ?_ (integrable_const _) ?_)
  · filter_upwards [eventually_ge_atTop R] with r hr using (l.value j hj r r hr).symm
  · filter_upwards [eventually_ge_atTop R] with r hr using (wave_int l.cone hr r).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop R] with r hr
    filter_upwards [l.cone] with q hq using wave_le hq hr r
  · filter_upwards [l.cone] with q hq
    by_cases hi : q i = 0
    · have hjq : q j = 0 := by nlinarith [transverse hq hj]
      simp [wave, lap, hi, hjq]
    · simp only [if_neg hi, ofReal_zero]
      apply squeeze_zero_norm (a := fun r => lap R r i q) _ (limLap (hq.1.lt_of_ne (Ne.symm hi)))
      intro r
      rw [wave, norm_mul, ← ofReal_cos, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (show 0 < lap R r i q from Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

lemma vanish (h : ConeFunction F χ R) (L : ∀ i, Law F χ R i) (i : Fin 4) :
    Tendsto (fun r => ∫ q, lap R r i q ∂(L i).m) atTop (𝓝 0) := by
  obtain ⟨j,hj⟩ : ∃ j, χ j = -χ i := by
    rcases h.sign i with e|e
    · rw [e]; exact h.minus
    · rw [e,neg_neg]; exact h.plus
  have ne : j ≠ i := by rintro rfl; rcases h.sign j with e|e <;> linarith
  have he : ((L i).mass : ℂ) = -((L j).mass:ℂ) := by
    apply tendsto_nhds_unique (diag (L i) ne)
    apply ((diag (L j) ne.symm).neg).congr
    intro r
    rw [hj, ofReal_neg, neg_mul, neg_neg, swap]
  have hp (k) : 0 ≤ (L k).mass := integral_nonneg (fun q => by split <;> norm_num)
  have z : (L i).mass = 0 := by
    have e := congrArg Complex.re he
    simp only [neg_re, ofReal_re] at e
    linarith [hp i, hp j]
  rw [← z]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
  · filter_upwards [eventually_ge_atTop R] with r hr using (lap_int (L i).cone hr).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop R] with r hr
    filter_upwards [(L i).cone] with q hq
    rw [Real.norm_eq_abs, abs_of_pos (show 0 < lap R r i q from Real.exp_pos _)]
    exact lap_le hq hr
  · exact integrable_const _
  · filter_upwards [(L i).cone] with q hq
    split
    · rename_i e; simp [lap,e]
    · rename_i e; exact limLap (hq.1.lt_of_ne (Ne.symm e))
