import ChargeLimit.FullRead

/-! A single common height suffices for uniqueness. A complex line
joins the horizontal plane to each point of the ordered Euclidean
chamber. Its real axis lies in the plane, and its segment from zero
to i is inside the tube. -/
noncomputable section
open Paper Complex Filter
open scoped Topology
namespace ChargeLimit.Ordered
variable {k : ℕ}

def joinHeight (y : Points k) (z : ℂ) : ComplexPoints k := fun i μ =>
  if μ = 3 then (↑(tick 1 i) - (y i 3:ℂ)) * z - tick 1 i * I else y i μ

lemma joinHeight_diff (y : Points k) : Differentiable ℂ (joinHeight y) := by
  refine differentiable_pi.mpr fun i => differentiable_pi.mpr fun μ => ?_
  unfold joinHeight
  split <;> fun_prop

lemma joinHeight_end (y : Points k) : joinHeight y I = euclidean y := by
  funext i μ
  simp only [joinHeight,euclidean]
  split
  · ring
  · rfl

lemma joinHeight_plane (y : Points k) (r : ℝ) :
    ∃ x : Points k, joinHeight y r = shifted 1 x := by
  refine ⟨fun i => WithLp.toLp 2 (fun μ =>
    if μ = 3 then (tick 1 i - y i 3)*r else y i μ), ?_⟩
  funext i μ
  by_cases hm : μ = 3 <;> simp [joinHeight,shifted,hm,tick]

lemma joinHeight_tube {y : Points k} (hy : y ∈ chamber k) :
    Set.MapsTo (joinHeight y) (segment ℝ 0 I) (tube k) := by
  rintro _ ⟨a,b,ha,hb,hab,rfl⟩ i j hij
  let t (u : Fin k) := a * tick 1 u + b * y u 3
  have h : t j < t i := by
    have h₁ : tick 1 j < tick 1 i := by linarith [gap zero_lt_one hij]
    have h₂ := hy i j hij
    unfold t
    rcases ha.eq_or_lt with he|he
    · have he' : b = 1 := by linarith
      simpa [← he,he'] using h₂
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h₁ he)
        (mul_le_mul_of_nonneg_left h₂.le hb)
  have ht (μ : Fin 4) :
      (joinHeight y (a • 0 + b • I) i μ - joinHeight y (a • 0 + b • I) j μ).im =
        if μ = 3 then t j - t i else 0 := by
    by_cases hm : μ = 3
    · simp [joinHeight,hm,t,show a = 1-b by linarith]; ring
    · simp [joinHeight,hm]
  constructor
  · simpa only [ht,if_true] using sub_neg.mpr h
  · simp only [lorentzForm,ht]
    simpa [metric,Fin.sum_univ_four,pow_two] using sq_pos_of_ne_zero (sub_ne_zero.mpr h.ne)

variable {F G : ComplexPoints k → ℂ} {y : Points k}

lemma joinHeight_analytic (hF : DifferentiableOn ℂ F (tube k)) (hy : y ∈ chamber k) :
    AnalyticOnNhd ℂ (F ∘ joinHeight y) (segment ℝ 0 I) := by
  have ho := (tube_open k).preimage (joinHeight_diff y).continuous
  have hd : DifferentiableOn ℂ (F ∘ joinHeight y) (joinHeight y ⁻¹' tube k) :=
    hF.comp (joinHeight_diff y).differentiableOn (fun _ h => h)
  exact fun _ hz => hd.analyticOnNhd ho _ (joinHeight_tube hy hz)

theorem height_unique (hF : DifferentiableOn ℂ F (tube k))
    (hG : DifferentiableOn ℂ G (tube k))
    (he : ∀ x, F (shifted 1 x) = G (shifted 1 x)) (hy : y ∈ chamber k) :
    F (euclidean y) = G (euclidean y) := by
  have ht : Tendsto (fun n => (node n:ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨nodes_tend,Eventually.of_forall fun n => ?_⟩
    exact ofReal_ne_zero.mpr (node_pos n).ne'
  have h : ∃ᶠ z in 𝓝[≠] (0:ℂ), (F ∘ joinHeight y) z = (G ∘ joinHeight y) z := by
    refine ht.frequently (Frequently.of_forall fun n => ?_)
    obtain ⟨x,hx⟩ := joinHeight_plane y (node n)
    simp only [Function.comp_apply,hx,he]
  have hu := (joinHeight_analytic hF hy).eqOn_of_preconnected_of_frequently_eq
    (joinHeight_analytic hG hy) (convex_segment _ _).isPreconnected
    (left_mem_segment ℝ 0 I) h (right_mem_segment ℝ 0 I)
  simpa only [Function.comp_apply,joinHeight_end] using hu

end ChargeLimit.Ordered
