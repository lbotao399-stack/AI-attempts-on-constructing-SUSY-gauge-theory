import SchwartzKernel.Proportional

/-! # Smearing with a function of the center

`conv g η x = ∫ g(z) η(x - z) dz`. A functional `ℓ` that is linear and bounded near the support of `g` satisfies
`ℓ (conv g η) = ∫ g(z) ℓ(η(· - z)) dz = ∫ η(u) ℓ(g(· - u)) du`. The first form gives a bound (`Loc.conv_bound`). By the second form
`ℓ (conv g η_j) → ℓ g` for functions `η_j` of integral one whose supports shrink to the origin (`Loc.conv_limit`). -/

noncomputable section

open scoped ContDiff SchwartzMap Topology Convolution
open MeasureTheory Filter Metric

namespace Shell

open SchwartzKernel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- All points at distance at most `s` from `S` lie in `K`. -/
def Near (s : ℝ) (S K : Set V) : Prop := ∀ y ∈ S, closedBall y s ⊆ K

theorem tr_near {f : 𝓢(V, ℂ)} {S K : Set V} {s : ℝ} (hK : IsClosed K) (n : Near s S K) {z : V} (hz : z ∈ S)
    (hf : tsupport f ⊆ closedBall 0 s) : tsupport (tr f z) ⊆ K := by
  refine closure_minimal (fun x hx => n z hz ?_) hK
  rw [Function.mem_support, tr_apply] at hx
  simpa [dist_eq_norm] using hf (subset_tsupport _ hx)

theorem tr_near' {f : 𝓢(V, ℂ)} {K : Set V} {s : ℝ} (hK : IsClosed K) (n : Near s (tsupport f) K) {u : V} (hu : ‖u‖ ≤ s) :
    tsupport (tr f u) ⊆ K := by
  refine closure_minimal (fun x hx => ?_) hK
  rw [Function.mem_support, tr_apply] at hx
  refine n _ (subset_tsupport _ hx) ?_
  rwa [mem_closedBall, dist_eq_norm, sub_sub_cancel]

section
variable {K : Set V} {ℓ : 𝓢(V, ℂ) → ℂ}

/-- The functional is continuous along continuous families. -/
theorem Loc.comp_continuous (h : Loc K ℓ) (hK : IsClosed K) {A : Type*} [TopologicalSpace A] {G : A → 𝓢(V, ℂ)} (hG : Continuous G)
    (hs : ∀ a, tsupport (G a) ⊆ K) : Continuous fun a => ℓ (G a) := by
  obtain ⟨C, m, hC, hb⟩ := h.bdd
  rw [continuous_iff_continuousAt]
  intro a
  have c : Continuous fun b => C * sn m (G b - G a) := continuous_const.mul ((continuous_sn m).comp (hG.sub continuous_const))
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun b => ?_) (by simpa using c.tendsto a))
  have l := h.lin (-1) (G a) (G b) (hs a) (hs b)
  rw [show (-1 : ℂ) • G a + G b = G b - G a by rw [neg_one_smul, neg_add_eq_sub]] at l
  rw [show ℓ (G b) - ℓ (G a) = ℓ (G b - G a) by rw [l]; ring]
  exact hb _ ((suppIn K hK).sub_mem (x := G b) (y := G a) (hs b) (hs a))

theorem Loc.smul_eq (h : Loc K ℓ) {f : 𝓢(V, ℂ)} (c : ℂ) (hf : c ≠ 0 → tsupport f ⊆ K) : ℓ (c • f) = c * ℓ f := by
  by_cases hc : c = 0
  · rw [hc, zero_smul, h.zero, zero_mul]
  · have l := h.lin c f 0 (hf hc) (tsupport_zero_sub _)
    rwa [add_zero, h.zero, add_zero] at l

end

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- `∫ g(z) η(x - z) dz`. -/
def conv (g η : 𝓢(V, ℂ)) (hg : HasCompactSupport g) (hη : HasCompactSupport η) : 𝓢(V, ℂ) :=
  ofCompact ((g : V → ℂ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] (η : V → ℂ))
    (hη.contDiff_convolution_right _ g.continuous.locallyIntegrable (η.smooth ⊤)) (hg.convolution _ hη)

theorem conv_apply (g η : 𝓢(V, ℂ)) (hg : HasCompactSupport g) (hη : HasCompactSupport η) (x : V) :
    conv g η hg hη x = ∫ z, g z * η (x - z) := rfl

theorem conv_apply' (g η : 𝓢(V, ℂ)) (hg : HasCompactSupport g) (hη : HasCompactSupport η) (x : V) :
    conv g η hg hη x = ∫ u, η u * g (x - u) := by
  rw [conv_apply, ← integral_sub_left_eq_self (fun u => η u * g (x - u)) volume x]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [sub_sub_cancel]
  exact mul_comm _ _

theorem conv_support {g η : 𝓢(V, ℂ)} (hg : HasCompactSupport g) (hη : HasCompactSupport η) {K : Set V} {s : ℝ} (hK : IsClosed K)
    (n : Near s (tsupport g) K) (hs : tsupport η ⊆ closedBall 0 s) : tsupport (conv g η hg hη) ⊆ K := by
  refine closure_minimal (fun x hx => ?_) hK
  by_contra h
  refine hx ?_
  rw [conv_apply, ← integral_zero V ℂ (μ := volume)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_contra h0
  refine h (n z (subset_tsupport _ (left_ne_zero_of_mul h0)) ?_)
  simpa [dist_eq_norm] using hs (subset_tsupport _ (right_ne_zero_of_mul h0))

variable {K : Set V} {ℓ : 𝓢(V, ℂ) → ℂ}

theorem Loc.weighted_integrable (h : Loc K ℓ) (hK : IsClosed K) {w f : 𝓢(V, ℂ)} (hw : HasCompactSupport w) (hf : HasCompactSupport f)
    (hs : ∀ z, w z ≠ 0 → tsupport (tr f z) ⊆ K) : Integrable fun z => w z * ℓ (tr f z) := by
  have hs' (z : V) : tsupport (w z • tr f z : 𝓢(V, ℂ)) ⊆ K := by
    by_cases ht : w z = 0
    · rw [ht, zero_smul]; exact tsupport_zero_sub _
    · exact (suppIn _ hK).smul_mem _ (x := tr f z) (hs z ht)
  have c := Loc.comp_continuous h hK (w.continuous.smul (continuous_tr f hf)) hs'
  refine (Continuous.integrable_of_hasCompactSupport c (hw.mono fun t ht h0 => ht ?_)).congr
    (Eventually.of_forall fun z => Loc.smul_eq h _ (hs z))
  change ℓ (w t • tr f t) = 0
  rw [show w t = 0 from h0, zero_smul, h.zero]

/-- The functional under a weighted integral of translates. -/
theorem Loc.weighted (h : Loc K ℓ) (hK : IsClosed K) {w f k : 𝓢(V, ℂ)} (hw : HasCompactSupport w) (hf : HasCompactSupport f)
    (hs : ∀ z, w z ≠ 0 → tsupport (tr f z) ⊆ K) (ks : tsupport k ⊆ K) (e : ∀ x, k x = ∫ z, w z * f (x - z)) :
    ∫ z, w z * ℓ (tr f z) = ℓ k := by
  have hG : Continuous fun z => w z • tr f z := w.continuous.smul (continuous_tr f hf)
  have hs' (z : V) : tsupport (w z • tr f z : 𝓢(V, ℂ)) ⊆ K := by
    by_cases ht : w z = 0
    · rw [ht, zero_smul]; exact tsupport_zero_sub _
    · exact (suppIn _ hK).smul_mem _ (x := tr f z) (hs z ht)
  have int (m : ℕ) : Integrable fun z => sn m (w z • tr f z) := by
    refine Continuous.integrable_of_hasCompactSupport ((continuous_sn m).comp hG) (hw.mono fun t ht => ?_)
    intro h0
    refine ht ?_
    change sn m (w t • tr f t) = 0
    rw [show w t = 0 from h0, zero_smul, map_zero]
  have key := h.integral hK _ hG hs' k ks (fun x => by
    rw [e]; exact integral_congr_ae (Eventually.of_forall fun t => by simp only [SchwartzMap.smul_apply, tr_apply, smul_eq_mul])) int
  rw [← key]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  exact (Loc.smul_eq h _ (hs z)).symm

variable {g η : 𝓢(V, ℂ)} (hg : HasCompactSupport g) (hη : HasCompactSupport η) {s : ℝ}

theorem Loc.conv_left (h : Loc K ℓ) (hK : IsClosed K) (n : Near s (tsupport g) K) (hs : tsupport η ⊆ closedBall 0 s) :
    ∫ z, g z * ℓ (tr η z) = ℓ (conv g η hg hη) :=
  Loc.weighted h hK hg hη (fun _ hz => tr_near hK n (subset_tsupport _ hz) hs) (conv_support hg hη hK n hs) (conv_apply g η hg hη)

theorem Loc.conv_right (h : Loc K ℓ) (hK : IsClosed K) (n : Near s (tsupport g) K) (hs : tsupport η ⊆ closedBall 0 s) :
    ∫ u, η u * ℓ (tr g u) = ℓ (conv g η hg hη) :=
  Loc.weighted h hK hη hg (fun u hu => tr_near' hK n (by simpa using hs (subset_tsupport _ hu))) (conv_support hg hη hK n hs)
    (conv_apply' g η hg hη)

/-- A bound for all centers gives a bound after smearing. -/
theorem Loc.conv_bound (h : Loc K ℓ) (hK : IsClosed K) (n : Near s (tsupport g) K) (hs : tsupport η ⊆ closedBall 0 s) {ε : ℝ}
    (hb : ∀ z ∈ tsupport g, ‖ℓ (tr η z)‖ ≤ ε) : ‖ℓ (conv g η hg hη)‖ ≤ (∫ z, ‖g z‖) * ε := by
  rw [← Loc.conv_left hg hη h hK n hs, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (g.integrable.norm.mul_const _) (Eventually.of_forall fun z => ?_)
  rw [norm_mul]
  by_cases hz : g z = 0
  · rw [hz, norm_zero, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (hb z (subset_tsupport _ hz)) (norm_nonneg _)

omit [MeasurableSpace V] [BorelSpace V] in
/-- Translation is continuous under the functional. -/
theorem Loc.continuousAt_tr (h : Loc K ℓ) (hK : IsClosed K) (hg : HasCompactSupport g) (s0 : 0 < s) (n : Near s (tsupport g) K) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, δ ≤ s ∧ ∀ u : V, ‖u‖ ≤ δ → ‖ℓ (tr g u) - ℓ g‖ ≤ ε := by
  obtain ⟨C, m, hC, hb⟩ := h.bdd
  have e0 : tr g 0 = g := by ext x; rw [tr_apply, sub_zero]
  have c : Tendsto (fun u => C * sn m (tr g u - g)) (𝓝 0) (𝓝 0) := by
    have c1 : Continuous fun u => C * sn m (tr g u - g) :=
      continuous_const.mul ((continuous_sn m).comp ((continuous_tr g hg).sub continuous_const))
    simpa [e0] using c1.tendsto 0
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff_ball.mp (c.eventually (gt_mem_nhds hε))
  refine ⟨min (δ / 2) s, lt_min (half_pos δ0) s0, min_le_right _ _, fun u hu => ?_⟩
  have u1 : tsupport (tr g u) ⊆ K := tr_near' hK n (hu.trans (min_le_right _ _))
  have u2 : tsupport g ⊆ K := fun x hx => n x hx (mem_closedBall_self s0.le)
  have l := h.lin (-1) g (tr g u) u2 u1
  rw [show (-1 : ℂ) • g + tr g u = tr g u - g by rw [neg_one_smul, neg_add_eq_sub]] at l
  have l' : ℓ (tr g u) - ℓ g = ℓ (tr g u - g) := by rw [l]; ring
  rw [l']
  refine (hb _ ((suppIn K hK).sub_mem (x := tr g u) (y := g) u1 u2)).trans (hδ u ?_).le
  rw [mem_ball_zero_iff]
  linarith [hu.trans (min_le_left _ _)]

/-- **Smeared shells converge.** The functions `η j` have integral one, bounded `L¹` norm and shrinking supports. -/
theorem Loc.conv_limit (h : Loc K ℓ) (hK : IsClosed K) (hg : HasCompactSupport g) (s0 : 0 < s) (n : Near s (tsupport g) K)
    {η : ℕ → 𝓢(V, ℂ)} (hη : ∀ j, HasCompactSupport (η j)) (one : ∀ j, ∫ x, η j x = 1) {B : ℝ} (hB : ∀ j, ∫ x, ‖η j x‖ ≤ B)
    (sh : ∀ δ > 0, ∀ᶠ j in atTop, tsupport (η j) ⊆ closedBall 0 δ) : Tendsto (fun j => ℓ (conv g (η j) hg (hη j))) atTop (𝓝 (ℓ g)) := by
  have B0 : 0 ≤ B := (integral_nonneg fun _ => norm_nonneg _).trans (hB 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, δ0, δs, hδ⟩ := Loc.continuousAt_tr h hK hg s0 n (ε := ε / (2 * (B + 1))) (by positivity)
  filter_upwards [sh δ δ0] with j hj
  have hj' : tsupport (η j) ⊆ closedBall 0 s := hj.trans (closedBall_subset_closedBall δs)
  have i0 := (η j).integrable (μ := volume)
  have gx (u : V) : ‖η j u * (ℓ (tr g u) - ℓ g)‖ ≤ ‖η j u‖ * (ε / (2 * (B + 1))) := by
    rw [norm_mul]
    by_cases hu : η j u = 0
    · rw [hu, norm_zero, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hδ u (by simpa using hj (subset_tsupport _ hu))) (norm_nonneg _)
  have e : ℓ (conv g (η j) hg (hη j)) - ℓ g = ∫ u, η j u * (ℓ (tr g u) - ℓ g) := by
    have ci : Integrable fun u => η j u * ℓ (tr g u) := Loc.weighted_integrable h hK (hη j) hg fun u hu =>
      tr_near' hK n (by simpa using hj' (subset_tsupport _ hu))
    simp only [mul_sub]
    rw [integral_sub ci (i0.mul_const _), Loc.conv_right hg (hη j) h hK n hj', integral_mul_const, one, one_mul]
  rw [dist_eq_norm, e]
  calc _ ≤ ∫ u, ‖η j u‖ * (ε / (2 * (B + 1))) := norm_integral_le_of_norm_le (i0.norm.mul_const _) (Eventually.of_forall gx)
    _ = (∫ u, ‖η j u‖) * (ε / (2 * (B + 1))) := integral_mul_const _ _
    _ ≤ B * (ε / (2 * (B + 1))) := mul_le_mul_of_nonneg_right (hB j) (by positivity)
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith

end Shell
