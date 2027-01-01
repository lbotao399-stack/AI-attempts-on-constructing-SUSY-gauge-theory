import TargetExactClauses.SchwartzDifference
import TargetProductAtlas.Distributions
import TargetReconstruction.Derivative
import TargetReconstruction.Statements.Root

/-!
# Continuum `LabelLaws.derivative` from finite-lattice difference identities

Derives the continuum derivative law for smeared correlations from exact finite-lattice
backward or central difference identities (`OneSite.Difference`), using uniform Schwartz
seminorm bounds (`UniformBound` / `JointBudget` / `LatticeLimit.bounded`) and convergence
(`CompactDistributions` / `LatticeLimit.converges` / single-sequence cutoff limits), and
then derives the pointwise `LabelLaws.derivative` (`Deriv.IsDerivative`) via local
integration by parts, the du Bois-Reymond lemma, and (when starting only from `ordered k`)
adjacent-swap parity symmetry plus density of distinct-time configurations.
-/

namespace TargetExactClauses
open Filter Topology Set MeasureTheory Complex Paper
open TargetReconstruction TargetReconstruction.UniformOrder
open scoped SchwartzMap ContDiff ComplexConjugate BigOperators
noncomputable section

/-! ## Compact shift neighborhoods in open sets -/

theorem exists_compact_shift_neighborhood {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K₀ U : Set E} (hK₀ : IsCompact K₀) (hU : IsOpen U)
    (hKU : K₀ ⊆ U) (e : E) :
    ∃ (K : Set E) (δ : ℝ), IsCompact K ∧ K₀ ⊆ K ∧ K ⊆ U ∧ 0 < δ ∧
      ∀ y ∈ K₀, ∀ t : ℝ, |t| ≤ δ → y + t • e ∈ K := by
  rcases K₀.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, 1, isCompact_empty, Subset.rfl, empty_subset _, one_pos, fun _ hy => False.elim hy⟩
  · obtain ⟨r, hr, hthick⟩ := hK₀.exists_thickening_subset_open hU hKU
    refine ⟨Metric.cthickening (r / 2) K₀, r / (2 * (‖e‖ + 1)), hK₀.cthickening,
      Metric.self_subset_cthickening K₀,
      (Metric.cthickening_subset_thickening' hr (half_lt_self hr) K₀).trans hthick,
      by positivity, fun y hy t ht => ?_⟩
    have hdist : dist (y + t • e) y ≤ r / 2 := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have h1 : |t| * ‖e‖ ≤ (r / (2 * (‖e‖ + 1))) * ‖e‖ :=
        mul_le_mul_of_nonneg_right ht (norm_nonneg e)
      have h2 : (r / (2 * (‖e‖ + 1))) * ‖e‖ ≤ r / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
        nlinarith [norm_nonneg e]
      exact h1.trans h2
    exact Metric.closedBall_subset_cthickening hy (r / 2) hdist

/-! ## Part 1: Smeared continuum derivative law from finite-lattice differences -/

/-- Passage of an exact finite-lattice backward difference identity to the continuum limit
for any double-indexed linear array `ArrayForm E` (matching `LatticeLimit` and
`CompactDistributions`). -/
theorem arrayForm_limit_derivative_of_backwardDiff
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A_v A_dv : ArrayForm E} {a : ℕ → ℕ → ℝ}
    (ha_pos : ∀ m n, 0 < a m n) (ha_zero : ∀ m, Tendsto (a m) atTop (𝓝 0))
    {U K₀ : Set E} (hU : IsOpen U) (hK₀ : IsCompact K₀) (hKU : K₀ ⊆ U)
    (hbound : ∀ K, IsCompact K → K ⊆ U → UniformBound A_v K)
    {e : E} {f : 𝓢(E, ℂ)} (hf : f ∈ testsOn K₀)
    (hdiff : ∀ᶠ m in atTop, ∀ᶠ n in atTop, A_dv m n f = A_v m n (backwardDiffQuot e (a m n) f))
    {g : ℕ → ℕ} (hg : StrictMono g) {S_dv S_v : ℕ → ℂ} {z_dv z_v : ℂ}
    (hinner_dv : ∀ᶠ m in atTop, Tendsto (fun n => A_dv m n f) atTop (𝓝 (S_dv m)))
    (houter_dv : Tendsto (fun i => S_dv (g i)) atTop (𝓝 z_dv))
    (hinner_v : ∀ᶠ m in atTop, Tendsto (fun n => A_v m n (partialDeriv e f)) atTop (𝓝 (S_v m)))
    (houter_v : Tendsto (fun i => S_v (g i)) atTop (𝓝 z_v)) :
    z_dv = -z_v := by
  obtain ⟨K, δ, hK, hK₀K, hKU', hδ, hshift⟩ := exists_compact_shift_neighborhood hK₀ hU hKU e
  obtain ⟨C, s, hC⟩ := hbound K hK hKU'
  have hS_eq : ∀ᶠ m in atTop, S_dv m = -S_v m := by
    filter_upwards [hdiff, hC, hinner_dv, hinner_v] with m hdm hCm hdv hv
    have ha_ne : Tendsto (a m) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (ha_zero m)
        (Eventually.of_forall fun n => (ha_pos m n).ne')
    have hgauge_lim : Tendsto (fun n => |C| * gauge s (backwardDiffQuot e (a m n) f - (-partialDeriv e f)))
        atTop (𝓝 0) := by
      have h0 := (tendsto_gauge_backwardDiffQuot e f s).comp ha_ne
      simpa [UniformOrder.gauge] using h0.const_mul |C|
    have hsub_lim : Tendsto (fun n => A_dv m n f - (-A_v m n (partialDeriv e f))) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hgauge_lim
      have hsmall : ∀ᶠ n in atTop, |a m n| ≤ δ := by
        have hlt : ∀ᶠ n in atTop, |a m n| < δ :=
          ((continuous_abs.tendsto 0).comp (ha_zero m)).eventually (by simpa using gt_mem_nhds hδ)
        exact hlt.mono fun _ h => h.le
      filter_upwards [hdm, hCm, hsmall] with n hdn hCn hsm
      rw [hdn, ← map_neg (A_v m n), ← map_sub (A_v m n)]
      have hsupp1 : tsupport (backwardDiffQuot e (a m n) f : E → ℂ) ⊆ K :=
        tsupport_backwardDiffQuot_subset e (a m n) f (hf.trans hK₀K)
          fun y hy => hshift y (hf hy) (a m n) hsm
      have hsupp2 : tsupport ((-partialDeriv e f : 𝓢(E, ℂ)) : E → ℂ) ⊆ K := by
        refine (tsupport_neg (partialDeriv e f : E → ℂ)).subset.trans ?_
        exact (tsupport_partialDeriv_subset e f).trans (hf.trans hK₀K)
      have hsupp_diff : backwardDiffQuot e (a m n) f - (-partialDeriv e f) ∈ testsOn K :=
        tsupport_sub_subset hK.isClosed hsupp1 hsupp2
      exact (hCn _ hsupp_diff).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) (apply_nonneg _ _))
    have hsub_lim' : Tendsto (fun n => A_dv m n f - (-A_v m n (partialDeriv e f))) atTop
        (𝓝 (S_dv m - (-S_v m))) := hdv.sub hv.neg
    have hzero : S_dv m - (-S_v m) = 0 := tendsto_nhds_unique hsub_lim' hsub_lim
    exact sub_eq_zero.mp hzero
  have houter_eq : Tendsto (fun i => S_dv (g i)) atTop (𝓝 (-z_v)) := by
    refine houter_v.neg.congr' ?_
    filter_upwards [hg.tendsto_atTop.eventually hS_eq] with i hi
    exact hi.symm
  exact tendsto_nhds_unique houter_dv houter_eq

/-- Central-difference twin of `arrayForm_limit_derivative_of_backwardDiff`. -/
theorem arrayForm_limit_derivative_of_centralDiff
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A_v A_dv : ArrayForm E} {a : ℕ → ℕ → ℝ}
    (ha_pos : ∀ m n, 0 < a m n) (ha_zero : ∀ m, Tendsto (a m) atTop (𝓝 0))
    {U K₀ : Set E} (hU : IsOpen U) (hK₀ : IsCompact K₀) (hKU : K₀ ⊆ U)
    (hbound : ∀ K, IsCompact K → K ⊆ U → UniformBound A_v K)
    {e : E} {f : 𝓢(E, ℂ)} (hf : f ∈ testsOn K₀)
    (hdiff : ∀ᶠ m in atTop, ∀ᶠ n in atTop, A_dv m n f = A_v m n (centralDiffQuot e (a m n) f))
    {g : ℕ → ℕ} (hg : StrictMono g) {S_dv S_v : ℕ → ℂ} {z_dv z_v : ℂ}
    (hinner_dv : ∀ᶠ m in atTop, Tendsto (fun n => A_dv m n f) atTop (𝓝 (S_dv m)))
    (houter_dv : Tendsto (fun i => S_dv (g i)) atTop (𝓝 z_dv))
    (hinner_v : ∀ᶠ m in atTop, Tendsto (fun n => A_v m n (partialDeriv e f)) atTop (𝓝 (S_v m)))
    (houter_v : Tendsto (fun i => S_v (g i)) atTop (𝓝 z_v)) :
    z_dv = -z_v := by
  obtain ⟨K, δ, hK, hK₀K, hKU', hδ, hshift⟩ := exists_compact_shift_neighborhood hK₀ hU hKU e
  obtain ⟨C, s, hC⟩ := hbound K hK hKU'
  have hS_eq : ∀ᶠ m in atTop, S_dv m = -S_v m := by
    filter_upwards [hdiff, hC, hinner_dv, hinner_v] with m hdm hCm hdv hv
    have ha_ne : Tendsto (a m) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (ha_zero m)
        (Eventually.of_forall fun n => (ha_pos m n).ne')
    have hgauge_lim : Tendsto (fun n => |C| * gauge s (centralDiffQuot e (a m n) f - (-partialDeriv e f)))
        atTop (𝓝 0) := by
      have h0 := (tendsto_gauge_centralDiffQuot e f s).comp ha_ne
      simpa [UniformOrder.gauge] using h0.const_mul |C|
    have hsub_lim : Tendsto (fun n => A_dv m n f - (-A_v m n (partialDeriv e f))) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hgauge_lim
      have hsmall : ∀ᶠ n in atTop, |a m n| ≤ δ := by
        have hlt : ∀ᶠ n in atTop, |a m n| < δ :=
          ((continuous_abs.tendsto 0).comp (ha_zero m)).eventually (by simpa using gt_mem_nhds hδ)
        exact hlt.mono fun _ h => h.le
      filter_upwards [hdm, hCm, hsmall] with n hdn hCn hsm
      rw [hdn, ← map_neg (A_v m n), ← map_sub (A_v m n)]
      have hsupp1 : tsupport (centralDiffQuot e (a m n) f : E → ℂ) ⊆ K :=
        tsupport_centralDiffQuot_subset e (a m n) f
          (fun y hy => hshift y (hf hy) (a m n) hsm)
          (fun y hy => by
            simpa [sub_eq_add_neg, neg_smul] using hshift y (hf hy) (-(a m n)) (by simpa [abs_neg] using hsm))
      have hsupp2 : tsupport ((-partialDeriv e f : 𝓢(E, ℂ)) : E → ℂ) ⊆ K := by
        refine (tsupport_neg (partialDeriv e f : E → ℂ)).subset.trans ?_
        exact (tsupport_partialDeriv_subset e f).trans (hf.trans hK₀K)
      have hsupp_diff : centralDiffQuot e (a m n) f - (-partialDeriv e f) ∈ testsOn K :=
        tsupport_sub_subset hK.isClosed hsupp1 hsupp2
      exact (hCn _ hsupp_diff).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) (apply_nonneg _ _))
    have hsub_lim' : Tendsto (fun n => A_dv m n f - (-A_v m n (partialDeriv e f))) atTop
        (𝓝 (S_dv m - (-S_v m))) := hdv.sub hv.neg
    exact sub_eq_zero.mp (tendsto_nhds_unique hsub_lim' hsub_lim)
  have houter_eq : Tendsto (fun i => S_dv (g i)) atTop (𝓝 (-z_v)) := by
    refine houter_v.neg.congr' ?_
    filter_upwards [hg.tendsto_atTop.eventually hS_eq] with i hi
    exact hi.symm
  exact tendsto_nhds_unique houter_dv houter_eq

/-- Direct specialization to `TargetProductAtlas.Distributions.CompactDistributions` and
`JointBudget`: any exact lattice backward-difference identity between target label tuples
`l_dv` and `l_v` passes directly to the selected compact distribution functionals. -/
theorem compactDistributions_derivative_of_backwardDiff
    {c : SU2 → ℝ} {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ}
    {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ} {g : ℕ → ℕ}
    (hg : StrictMono g)
    (ha_pos : ∀ m n, 0 < a m n) (ha_zero : ∀ m, Tendsto (a m) atTop (𝓝 0))
    (hB : JointBudget c N a β Z) (hD : CompactDistributions c N a β Z g)
    {k : ℕ} (l_v l_dv : Fin k → Paper.Field) (i : Fin k) (μ : Fin 4)
    {K₀ : Set (Sites k)} (hK₀ : IsCompact K₀) (hO₀ : K₀ ⊆ ordered k)
    {T_v T_dv : supportModule K₀ →L[ℂ] ℂ}
    (hTv : ∀ f, T_v f = pairingValue (latticeForm c N a β Z l_v) g f.val ∧
      ∃ S : ℕ → ℂ, (∀ᶠ m in atTop, Tendsto (fun n => latticeForm c N a β Z l_v m n f.val) atTop (𝓝 (S m))) ∧
        Tendsto (fun j => S (g j)) atTop (𝓝 (T_v f)))
    (hTdv : ∀ f, T_dv f = pairingValue (latticeForm c N a β Z l_dv) g f.val ∧
      ∃ S : ℕ → ℂ, (∀ᶠ m in atTop, Tendsto (fun n => latticeForm c N a β Z l_dv m n f.val) atTop (𝓝 (S m))) ∧
        Tendsto (fun j => S (g j)) atTop (𝓝 (T_dv f)))
    (f : supportModule K₀)
    (hdiff : ∀ᶠ m in atTop, ∀ᶠ n in atTop,
      latticeForm c N a β Z l_dv m n f.val =
        latticeForm c N a β Z l_v m n (backwardDiffQuot (Deriv.step i μ) (a m n) f.val)) :
    T_dv f = -T_v ⟨partialDeriv (Deriv.step i μ) f.val,
      (tsupport_partialDeriv_subset _ f.val).trans f.property⟩ := by
  have _ := hD
  let df : supportModule K₀ :=
    ⟨partialDeriv (Deriv.step i μ) f.val, (tsupport_partialDeriv_subset _ f.val).trans f.property⟩
  obtain ⟨_, S_dv, hinner_dv, houter_dv⟩ := hTdv f
  obtain ⟨_, S_v, hinner_v, houter_v⟩ := hTv df
  exact arrayForm_limit_derivative_of_backwardDiff ha_pos ha_zero
    Deriv.isOpen_decreasing hK₀ hO₀
    (fun K hK hO => hB k l_v K hK hO)
    f.property hdiff hg hinner_dv houter_dv hinner_v houter_v

/-- Single-sequence cutoff limit version (directly matching `OneSite.Difference` at a fixed
period `d` with spacing `a n = d / N n → 0`). -/
theorem singleSequence_limit_derivative_of_backwardDiff
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F_v F_dv : ℕ → (𝓢(E, ℂ) →ₗ[ℂ] ℂ)} {a : ℕ → ℝ}
    (ha_pos : ∀ n, 0 < a n) (ha_zero : Tendsto a atTop (𝓝 0))
    {U K₀ : Set E} (hU : IsOpen U) (hK₀ : IsCompact K₀) (hKU : K₀ ⊆ U)
    (hbound : ∀ K, IsCompact K → K ⊆ U → ∃ (C : ℝ) (s : Finset (ℕ × ℕ)),
      ∀ᶠ n in atTop, ∀ f : 𝓢(E, ℂ), tsupport (f : E → ℂ) ⊆ K →
        ‖F_v n f‖ ≤ C * s.sup (schwartzSeminormFamily ℂ E ℂ) f)
    {e : E} {f : 𝓢(E, ℂ)} (hf : tsupport (f : E → ℂ) ⊆ K₀)
    (hdiff : ∀ᶠ n in atTop, F_dv n f = F_v n (backwardDiffQuot e (a n) f))
    {z_dv z_v : ℂ}
    (hlim_dv : Tendsto (fun n => F_dv n f) atTop (𝓝 z_dv))
    (hlim_v : Tendsto (fun n => F_v n (partialDeriv e f)) atTop (𝓝 z_v)) :
    z_dv = -z_v := by
  exact arrayForm_limit_derivative_of_backwardDiff
    (A_v := fun _ n => F_v n) (A_dv := fun _ n => F_dv n) (a := fun _ n => a n)
    (fun _ n => ha_pos n) (fun _ => ha_zero) hU hK₀ hKU
    (fun K hK hO => by
      obtain ⟨C, s, hC⟩ := hbound K hK hO
      exact ⟨C, s, Eventually.of_forall fun _ => hC⟩)
    hf (Eventually.of_forall fun _ => hdiff) strictMono_id
    (Eventually.of_forall fun _ => hlim_dv) tendsto_const_nhds
    (Eventually.of_forall fun _ => hlim_v) tendsto_const_nhds

/-! ## Part 2: Du Bois-Reymond lemma and local integration by parts -/

/-- Du Bois-Reymond lemma on open subsets of `Fin k → Space`: a function continuous on an
open set `U` whose pairing with every compactly supported Schwartz test in `U` vanishes is
identically zero on `U`. -/
theorem eq_zero_of_integral_mul_schwartz_eq_zero {k : ℕ} {U : Set (Fin k → Space)}
    (hU : IsOpen U) {h : (Fin k → Space) → ℂ} (hh : ContinuousOn h U)
    (hint : ∀ f : 𝓢(Fin k → Space, ℂ), HasCompactSupport (f : (Fin k → Space) → ℂ) →
      tsupport (f : (Fin k → Space) → ℂ) ⊆ U → ∫ y, f y * h y = 0) :
    ∀ x ∈ U, h x = 0 := by
  intro x hx
  by_contra hne
  let c : ℂ := conj (h x)
  have hpos : 0 < (c * h x).re := by
    have hre : (c * h x).re = ‖h x‖ ^ 2 := by
      have hm : c * h x = ((‖h x‖ ^ 2 : ℝ) : ℂ) := by
        simpa [c, Complex.ofReal_pow] using Complex.conj_mul' (h x)
      rw [hm, Complex.ofReal_re]
    rw [hre]
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hcont_re : ContinuousAt (fun y => (c * h y).re) x := by
    have hch : ContinuousAt h x := hh.continuousAt (hU.mem_nhds hx)
    exact Complex.continuous_re.continuousAt.comp (continuousAt_const.mul hch)
  have hnhds : {y | (c * h x).re / 2 < (c * h y).re} ∩ U ∈ 𝓝 x :=
    Filter.inter_mem (hcont_re.eventually (lt_mem_nhds (half_lt_self hpos))) (hU.mem_nhds hx)
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let r : ℝ := R / 2
  have hr : 0 < r := half_pos hR
  have hcb : Metric.closedBall x r ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hR)).trans (hball.trans inter_subset_right)
  have hcb_re : ∀ y ∈ Metric.closedBall x r, (c * h x).re / 2 < (c * h y).re :=
    fun y hy => (hball (Metric.closedBall_subset_ball (half_lt_self hR) hy)).1
  let b : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hb_cs : HasCompactSupport (fun y => (b y : ℂ)) :=
    b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hb_sm : ContDiff ℝ ∞ (fun y => (b y : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  let f : 𝓢(Fin k → Space, ℂ) := hb_cs.toSchwartzMap hb_sm
  have hf_supp : tsupport (f : (Fin k → Space) → ℂ) ⊆ U := by
    have hsub : tsupport (f : (Fin k → Space) → ℂ) ⊆ tsupport (b : (Fin k → Space) → ℝ) := by
      refine closure_minimal ?_ (isClosed_tsupport _)
      intro y hy
      exact subset_closure (by
        intro hby
        exact hy (by simp [f, hby]))
    exact hsub.trans (b.tsupport_eq.subset.trans hcb)
  have hzero : ∫ y, f y * h y = 0 := hint f hb_cs hf_supp
  let g : (Fin k → Space) → ℝ := fun y => b y * (c * h y).re
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ U
    · exact b.continuous.continuousAt.mul
        (Complex.continuous_re.continuousAt.comp (continuousAt_const.mul (hh.continuousAt (hU.mem_nhds hy))))
    · have hnotin : y ∉ Metric.closedBall x r := fun hmem => hy (hcb hmem)
      have hopen : (Metric.closedBall x r)ᶜ ∈ 𝓝 y := Metric.isClosed_closedBall.isOpen_compl.mem_nhds hnotin
      have hev : g =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [hopen] with z hz
        have hbz : b z = 0 := b.zero_of_le_dist (le_of_not_ge (by simpa [Metric.mem_closedBall] using hz))
        simp [g, hbz]
      exact (continuousAt_const.congr hev.symm)
  have hg_cs : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x r) fun y hy => ?_
    by_contra hnot
    have hbz : b y = 0 := b.zero_of_le_dist (le_of_not_ge (by simpa [Metric.mem_closedBall] using hnot))
    exact hy (by simp [g, hbz])
  have hg_int : Integrable g := hg_cont.integrable_of_hasCompactSupport hg_cs
  have hg_nonneg : 0 ≤ g := fun y => by
    by_cases hy : y ∈ Metric.closedBall x r
    · exact mul_nonneg b.nonneg (le_of_lt (lt_trans (half_pos hpos) (hcb_re y hy)))
    · have hbz : b y = 0 := b.zero_of_le_dist (le_of_not_ge (by simpa [Metric.mem_closedBall] using hy))
      simp [g, hbz]
  have hg_pos_x : g x ≠ 0 := by
    dsimp [g]
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr).le), one_mul]
    exact hpos.ne'
  have hint_pos : 0 < ∫ y, g y :=
    MeasureTheory.integral_pos_of_integrable_nonneg_nonzero hg_cont hg_int hg_nonneg hg_pos_x
  have hint_eq : ∫ y, g y = 0 := by
    have hfh_int : Integrable (fun y => c * (f y * h y)) := by
      have hfh_cont : Continuous (fun y => c * (f y * h y)) := by
        rw [continuous_iff_continuousAt]
        intro y
        by_cases hy : y ∈ U
        · exact continuousAt_const.mul (f.continuous.continuousAt.mul (hh.continuousAt (hU.mem_nhds hy)))
        · have hnotin : y ∉ Metric.closedBall x r := fun hmem => hy (hcb hmem)
          have hopen : (Metric.closedBall x r)ᶜ ∈ 𝓝 y := Metric.isClosed_closedBall.isOpen_compl.mem_nhds hnotin
          have hev : (fun z => c * (f z * h z)) =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
            filter_upwards [hopen] with z hz
            have hbz : b z = 0 := b.zero_of_le_dist (le_of_not_ge (by simpa [Metric.mem_closedBall] using hz))
            simp [f, hbz]
          exact continuousAt_const.congr hev.symm
      have hfh_cs : HasCompactSupport (fun y => c * (f y * h y)) := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x r) fun y hy => ?_
        by_contra hnot
        have hbz : b y = 0 := b.zero_of_le_dist (le_of_not_ge (by simpa [Metric.mem_closedBall] using hnot))
        exact hy (by simp [f, hbz])
      exact hfh_cont.integrable_of_hasCompactSupport hfh_cs
    have hre_int : ∫ y, (c * (f y * h y)).re = (∫ y, c * (f y * h y)).re :=
      Complex.reCLM.integral_comp_comm hfh_int
    have hpt : ∀ y, g y = (c * (f y * h y)).re := by
      intro y
      have hmul : c * (f y * h y) = (b y : ℂ) * (c * h y) := by
        simp [f]; ring
      rw [hmul, Complex.re_ofReal_mul]
    simp_rw [hpt]
    rw [hre_int, integral_const_mul, hzero, mul_zero, Complex.zero_re]
  linarith

/-- Helper: `Function.update x i (x i + t • EuclideanSpace.single μ 1) = x + t • Deriv.step i μ`. -/
theorem update_eq_add_step {k : ℕ} (x : Fin k → Space) (i : Fin k) (μ : Fin 4) (t : ℝ) :
    Function.update x i (x i + t • EuclideanSpace.single μ 1) = x + t • Deriv.step i μ := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [Deriv.step]
  · simp [Deriv.step, hj]

/-- Pointwise directional derivative on an open set `U ⊆ Fin k → Space` from a smeared
integration-by-parts identity `∫ f * g' = - ∫ (∂_{i,μ} f) * g`. -/
theorem hasDerivAt_of_smeared_derivative_open {k : ℕ} {U : Set (Fin k → Space)}
    (hU : IsOpen U) (i : Fin k) (μ : Fin 4)
    {g g' : (Fin k → Space) → ℂ} (hg : ContDiffOn ℝ 1 g U) (hg' : ContinuousOn g' U)
    (hsmear : ∀ f : 𝓢(Fin k → Space, ℂ), HasCompactSupport (f : (Fin k → Space) → ℂ) →
      tsupport (f : (Fin k → Space) → ℂ) ⊆ U →
      ∫ y, f y * g' y = -∫ y, partialDeriv (Deriv.step i μ) f y * g y)
    {x : Fin k → Space} (hx : x ∈ U) :
    HasDerivAt (fun t : ℝ => g (Function.update x i (x i + t • EuclideanSpace.single μ 1))) (g' x) 0 := by
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hU x hx
  let r : ℝ := R / 2
  have hr : 0 < r := half_pos hR
  have hcbU : Metric.closedBall x r ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hR)).trans hball
  let χ : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let gCut : (Fin k → Space) → ℂ := fun y => (χ y : ℂ) * g y
  have hgCut_cd : ContDiff ℝ 1 gCut := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ U
    · exact ((Complex.ofRealCLM.contDiff.comp χ.contDiff).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).contDiffAt.mul
        (hg.contDiffAt (hU.mem_nhds hy))
    · have hnotin : y ∉ Metric.closedBall x r := fun hmem => hy (hcbU hmem)
      have hopen : (Metric.closedBall x r)ᶜ ∈ 𝓝 y := Metric.isClosed_closedBall.isOpen_compl.mem_nhds hnotin
      have hev : gCut =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
        filter_upwards [hopen] with z hz
        have hχz : χ z = 0 := χ.zero_of_le_dist (le_of_not_ge (by simpa [Metric.mem_closedBall] using hz))
        simp [gCut, hχz]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hgCut_cs : HasCompactSupport gCut := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x r) fun y hy => ?_
    by_contra hnot
    have hχy : χ y = 0 := χ.zero_of_le_dist (le_of_not_ge (by simpa [Metric.mem_closedBall] using hnot))
    exact hy (by simp [gCut, hχy])
  have hgCut_eq_ball : ∀ y ∈ Metric.ball x (r / 2), gCut y = g y := fun y hy => by
    have h1 : χ y = 1 := χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    simp [gCut, h1]
  have hdiff_eq : fderiv ℝ gCut x (Deriv.step i μ) = g' x := by
    have hsub : Metric.ball x (r / 2) ⊆ U :=
      (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (half_lt_self hr).le)).trans hcbU
    have hcont_diff : ContinuousOn (fun y => fderiv ℝ gCut y (Deriv.step i μ) - g' y) (Metric.ball x (r / 2)) :=
      (((hgCut_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn).sub (hg'.mono hsub)
    have hzero_at_x : fderiv ℝ gCut x (Deriv.step i μ) - g' x = 0 := by
      refine eq_zero_of_integral_mul_schwartz_eq_zero Metric.isOpen_ball hcont_diff (fun f hf hfs => ?_)
        x (Metric.mem_ball_self (half_pos hr))
      have hfsU : tsupport (f : (Fin k → Space) → ℂ) ⊆ U := hfs.trans hsub
      have hline_f : ∀ y, HasLineDerivAt ℝ (f : (Fin k → Space) → ℂ) (partialDeriv (Deriv.step i μ) f y)
          y (Deriv.step i μ) := fun y => by
        rw [HasLineDerivAt, partialDeriv_apply]
        have h1 : HasDerivAt (fun t : ℝ => y + t • Deriv.step i μ) (Deriv.step i μ) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Deriv.step i μ)).const_add y
        have hfd : HasFDerivAt (f : (Fin k → Space) → ℂ) (fderiv ℝ (f : (Fin k → Space) → ℂ) y)
            (y + (0 : ℝ) • Deriv.step i μ) := by
          simpa using ((f.smooth 1).differentiable one_ne_zero y).hasFDerivAt
        exact hfd.comp_hasDerivAt 0 h1
      have hline_gCut : ∀ y, HasLineDerivAt ℝ gCut (fderiv ℝ gCut y (Deriv.step i μ)) y (Deriv.step i μ) := fun y => by
        rw [HasLineDerivAt]
        have h1 : HasDerivAt (fun t : ℝ => y + t • Deriv.step i μ) (Deriv.step i μ) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Deriv.step i μ)).const_add y
        have hfd : HasFDerivAt gCut (fderiv ℝ gCut y) (y + (0 : ℝ) • Deriv.step i μ) := by
          simpa using (hgCut_cd.differentiable one_ne_zero y).hasFDerivAt
        exact hfd.comp_hasDerivAt 0 h1
      have hint1 : Integrable (fun y => partialDeriv (Deriv.step i μ) f y * gCut y) :=
        ((partialDeriv (Deriv.step i μ) f).continuous.mul hgCut_cd.continuous).integrable_of_hasCompactSupport
          (hgCut_cs.mul_left)
      have hint2 : Integrable (fun y => f y * fderiv ℝ gCut y (Deriv.step i μ)) :=
        (f.continuous.mul ((hgCut_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
          (hf.mul_right)
      have hint3 : Integrable (fun y => f y * gCut y) :=
        (f.continuous.mul hgCut_cd.continuous).integrable_of_hasCompactSupport (hf.mul_right)
      have hibp := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
        (μ := (volume : Measure (Fin k → Space))) (B := ContinuousLinearMap.mul ℝ ℂ)
        (f := (f : (Fin k → Space) → ℂ)) (f' := (partialDeriv (Deriv.step i μ) f : (Fin k → Space) → ℂ))
        (g := gCut) (g' := fun y => fderiv ℝ gCut y (Deriv.step i μ)) (v := Deriv.step i μ)
        hint1 hint2 hint3 (fun y _ => hline_f y) (fun y _ => hline_gCut y)
      simp only [ContinuousLinearMap.mul_apply'] at hibp
      have hagree1 : ∫ y, partialDeriv (Deriv.step i μ) f y * gCut y =
          ∫ y, partialDeriv (Deriv.step i μ) f y * g y := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        by_cases hy : y ∈ Metric.ball x (r / 2)
        · dsimp only; rw [hgCut_eq_ball y hy]
        · have hnot : y ∉ tsupport (partialDeriv (Deriv.step i μ) f : (Fin k → Space) → ℂ) :=
            fun hm => hy (hfs (tsupport_partialDeriv_subset _ f hm))
          simp [image_eq_zero_of_notMem_tsupport hnot]
      have hint_fg' : Integrable (fun y => f y * g' y) := by
        have hc : Continuous (fun y => f y * g' y) := by
          rw [continuous_iff_continuousAt]
          intro y
          by_cases hy : y ∈ U
          · exact f.continuous.continuousAt.mul (hg'.continuousAt (hU.mem_nhds hy))
          · have hopen : (tsupport (f : (Fin k → Space) → ℂ))ᶜ ∈ 𝓝 y :=
              (isClosed_tsupport _).isOpen_compl.mem_nhds fun hm => hy (hfsU hm)
            have hev : (fun z => f z * g' z) =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
              filter_upwards [hopen] with z hz
              simp [image_eq_zero_of_notMem_tsupport hz]
            exact continuousAt_const.congr hev.symm
        exact hc.integrable_of_hasCompactSupport hf.mul_right
      have hsub_eq : ∫ y, f y * (fderiv ℝ gCut y (Deriv.step i μ) - g' y) =
          (∫ y, f y * fderiv ℝ gCut y (Deriv.step i μ)) - ∫ y, f y * g' y := by
        simp_rw [mul_sub]
        exact integral_sub hint2 hint_fg'
      rw [hsub_eq, hibp, hagree1, hsmear f hf hfsU, sub_self]
    exact sub_eq_zero.mp hzero_at_x
  have hge_ev : gCut =ᶠ[𝓝 x] g := by
    filter_upwards [Metric.ball_mem_nhds x (half_pos hr)] with y hy
    exact hgCut_eq_ball y hy
  have hfd_g : HasFDerivAt g (fderiv ℝ gCut x) (x + (0 : ℝ) • Deriv.step i μ) := by
    simpa using ((hgCut_cd.differentiable one_ne_zero x).hasFDerivAt).congr_of_eventuallyEq hge_ev.symm
  have hline : HasDerivAt (fun t : ℝ => x + t • Deriv.step i μ) (Deriv.step i μ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Deriv.step i μ)).const_add x
  have hfinal := hfd_g.comp_hasDerivAt (0 : ℝ) hline
  rw [hdiff_eq] at hfinal
  simpa [update_eq_add_step, Function.comp_def] using hfinal

/-! ## Part 3: Full `LabelLaws.derivative` (`Deriv.IsDerivative`) -/

theorem isOpen_injective_sites (k : ℕ) : IsOpen {y : Fin k → Space | Function.Injective y} := by
  have heq : {y : Fin k → Space | Function.Injective y} =
      ⋂ (i : Fin k) (j : Fin k) (_ : i ≠ j), {y : Fin k → Space | y i ≠ y j} := by
    ext y
    simp only [mem_setOf_eq, mem_iInter]
    constructor
    · intro hinj i j hij hEq
      exact hij (hinj hEq)
    · intro h i j hEq
      by_contra hij
      exact h i j hij hEq
  rw [heq]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_ne_fun (continuous_apply i) (continuous_apply j)

/-- Full `LabelLaws.derivative` (`Deriv.IsDerivative`) when the smeared derivative identity
holds on all compactly supported Schwartz tests in `{y | Function.Injective y}`. -/
theorem isDerivative_of_smeared_derivative {V : Type} [AddCommGroup V] [Module ℂ V]
    {G : Points V} {μ : Fin 4} {v dv : V}
    (hsmooth_v : ∀ k (i : Fin k) (u : Fin k → V),
      ContDiffOn ℝ 1 (fun y => G k y (Function.update u i v)) {y | Function.Injective y})
    (hcont_dv : ∀ k (i : Fin k) (u : Fin k → V),
      ContinuousOn (fun y => G k y (Function.update u i dv)) {y | Function.Injective y})
    (hsmear : ∀ k (i : Fin k) (u : Fin k → V) (f : 𝓢(Fin k → Space, ℂ)),
      HasCompactSupport (f : (Fin k → Space) → ℂ) →
      tsupport (f : (Fin k → Space) → ℂ) ⊆ {y | Function.Injective y} →
      ∫ y, f y * G k y (Function.update u i dv) =
        -∫ y, partialDeriv (Deriv.step i μ) f y * G k y (Function.update u i v)) :
    Deriv.IsDerivative G μ v dv := by
  intro k i u x hx
  exact hasDerivAt_of_smeared_derivative_open (isOpen_injective_sites k) i μ
    (hsmooth_v k i u) (hcont_dv k i u) (hsmear k i u) hx

/-! ## Lifting from `ordered k` (`TimeOrdered` / `LatticeLimit` domain) to all injective points -/

private lemma par_par {V : Type} [AddCommGroup V] [Module ℂ V] (o : Ops V) (v : V) :
    o.par (o.par v) = v := by
  have h : o.par * o.par = 1 := by
    change o.rot (-1, -1) * o.rot (-1, -1) = 1
    rw [← map_mul]
    have h1 : ((-1, -1) : SL2 × SL2) * (-1, -1) = 1 := by
      ext <;> simp
    rw [h1, map_one]
  exact congrFun (congrArg DFunLike.coe h) v

private lemma distinctTimes_closure {k : ℕ} {x : Fin k → Space} (hx : Function.Injective x) :
    x ∈ closure {y : Fin k → Space | Function.Injective y ∧ Function.Injective (fun j => y j 3)} := by
  let γ : ℝ → Fin k → Space := fun r j => x j + (r * (j.val : ℝ)) • EuclideanSpace.single 3 1
  have hcont : Continuous γ :=
    continuous_pi fun j => continuous_const.add ((continuous_id.mul continuous_const).smul continuous_const)
  have hlim : Tendsto γ (𝓝[>] 0) (𝓝 x) := by
    have h0 : γ 0 = x := by funext j; simp [γ]
    rw [← h0]
    exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hmem : ∀ᶠ r : ℝ in 𝓝[>] 0,
      γ r ∈ {y : Fin k → Space | Function.Injective y ∧ Function.Injective (fun j => y j 3)} := by
    have hinj : ∀ᶠ r : ℝ in 𝓝[>] 0, Function.Injective (γ r) :=
      hlim.eventually ((isOpen_injective_sites k).mem_nhds hx)
    have htime : ∀ᶠ r : ℝ in 𝓝[>] 0, Function.Injective (fun j => γ r j 3) := by
      have hpair : ∀ p : Fin k × Fin k, ∀ᶠ r : ℝ in 𝓝[>] 0, p.1 ≠ p.2 → γ r p.1 3 ≠ γ r p.2 3 := by
        intro ⟨a, b⟩
        by_cases hab : a = b
        · exact Eventually.of_forall fun _ h => False.elim (h hab)
        · let denom : ℝ := (a.val : ℝ) - (b.val : ℝ)
          have hden : denom ≠ 0 := by
            intro h0
            have : (a.val : ℝ) = (b.val : ℝ) := sub_eq_zero.mp h0
            exact hab (Fin.ext (Nat.cast_injective this))
          let r0 : ℝ := (x b 3 - x a 3) / denom
          let δ : ℝ := if 0 < r0 then r0 else 1
          have hδ : 0 < δ := by dsimp [δ]; split_ifs with h <;> linarith
          have hIoo : Ioo (0 : ℝ) δ ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT hδ
          filter_upwards [hIoo] with r ⟨hr0, hrδ⟩ _ heq
          have hr_ne : r ≠ r0 := by
            dsimp [δ] at hrδ
            split_ifs at hrδ with h
            · exact hrδ.ne
            · linarith
          have hcalc : r * denom = x b 3 - x a 3 := by
            have h1 : x a 3 + r * (a.val : ℝ) = x b 3 + r * (b.val : ℝ) := by
              simpa [γ] using heq
            dsimp [denom]; linarith
          have : r = r0 := (eq_div_iff hden).mpr hcalc
          exact hr_ne this
      have hall := eventually_all.mpr hpair
      filter_upwards [hall] with r hr a b hab
      by_contra hne
      exact hr (a, b) hne hab
    filter_upwards [hinj, htime] with r h1 h2
    exact ⟨h1, h2⟩
  exact mem_closure_of_tendsto hlim hmem

private def invCount {k : ℕ} (y : Fin k → Space) : ℕ :=
  (Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2 ∧ y p.1 3 < y p.2 3).card

private lemma exists_adj_inversion {k : ℕ} {y : Fin k → Space}
    (hpos : 0 < invCount y) :
    ∃ a b : Fin k, a.val + 1 = b.val ∧ y a 3 < y b 3 := by
  by_contra hno
  push Not at hno
  have hanti : ∀ (a b : Fin k), a < b → y b 3 ≤ y a 3 := by
    intro a b hab
    have hstep : ∀ d : ℕ, ∀ (a : Fin k) (h : a.val + d < k),
        y ⟨a.val + d, h⟩ 3 ≤ y a 3 := by
      intro d
      induction d with
      | zero => intro a _; simp
      | succ d ih =>
        intro a h
        have h' : a.val + d < k := Nat.lt_of_succ_lt h
        have hadj := hno ⟨a.val + d, h'⟩ ⟨a.val + d + 1, h⟩ rfl
        exact hadj.trans (ih a h')
    have hlt : a.val + (b.val - a.val) = b.val := Nat.add_sub_of_le hab.le
    have hle := hstep (b.val - a.val) a (hlt.symm ▸ b.isLt)
    have hfin : (⟨a.val + (b.val - a.val), hlt.symm ▸ b.isLt⟩ : Fin k) = b := Fin.ext hlt
    simpa [hfin] using hle
  obtain ⟨⟨a, b⟩, hp⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  linarith [hanti a b hp.1]

private lemma invCount_swap_adj_lt {k : ℕ} {y : Fin k → Space} {a b : Fin k}
    (hab : a.val + 1 = b.val) (hlt : y a 3 < y b 3) :
    invCount (y ∘ Equiv.swap a b) < invCount y := by
  let τ : Equiv.Perm (Fin k) := Equiv.swap a b
  let S := Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2 ∧ y p.1 3 < y p.2 3
  let T := Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2 ∧ (y ∘ τ) p.1 3 < (y ∘ τ) p.2 3
  have hab_lt : a < b := Fin.lt_def.mpr (by omega)
  have hmem : (a, b) ∈ S := by simp [S, hab_lt, hlt]
  have hmap : T.image (fun p => (τ p.1, τ p.2)) ⊆ S.erase (a, b) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨p1, p2⟩, hp, rfl⟩
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hp
    have hne : (τ p1, τ p2) ≠ (a, b) := by
      intro heq
      have h1 : τ p1 = a := congrArg Prod.fst heq
      have h2 : τ p2 = b := congrArg Prod.snd heq
      have hp1 : p1 = b := by simpa [τ] using congrArg τ h1
      have hp2 : p2 = a := by simpa [τ] using congrArg τ h2
      rw [hp1, hp2] at hp
      exact lt_asymm hp.1 hab_lt
    have hlt_tau : τ p1 < τ p2 := by
      have hp_val : p1.val < p2.val := hp.1
      by_cases h1a : p1 = a
      · by_cases h2b : p2 = b
        · exfalso
          have hbad : y b 3 < y a 3 := by simpa [τ, h1a, h2b] using hp.2
          linarith
        · have h2ne_a : p2 ≠ a := by rw [← h1a]; exact ne_of_gt hp.1
          have h2gt_b : b.val < p2.val := by
            have h1v : p1.val = a.val := congrArg Fin.val h1a
            have h2v : p2.val ≠ b.val := fun h => h2b (Fin.ext h)
            omega
          rw [h1a]
          simpa [τ, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h2ne_a h2b] using
            (Fin.lt_def.mpr h2gt_b)
      · by_cases h1b : p1 = b
        · have h2ne_a : p2 ≠ a := by
            intro h; rw [h1b, h] at hp; exact lt_asymm hp.1 hab_lt
          have h2ne_b : p2 ≠ b := by rw [← h1b]; exact ne_of_gt hp.1
          have h2gt_a : a.val < p2.val := by
            have h1v : p1.val = b.val := congrArg Fin.val h1b
            omega
          rw [h1b]
          simpa [τ, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h2ne_a h2ne_b] using
            (Fin.lt_def.mpr h2gt_a)
        · by_cases h2a : p2 = a
          · have h1lt_b : p1.val < b.val := by
              have h2v : p2.val = a.val := congrArg Fin.val h2a
              omega
            rw [h2a]
            simpa [τ, Equiv.swap_apply_of_ne_of_ne h1a h1b, Equiv.swap_apply_left] using
              (Fin.lt_def.mpr h1lt_b)
          · by_cases h2b : p2 = b
            · have h1lt_a : p1.val < a.val := by
                have h2v : p2.val = b.val := congrArg Fin.val h2b
                have h1v : p1.val ≠ a.val := fun h => h1a (Fin.ext h)
                omega
              rw [h2b]
              simpa [τ, Equiv.swap_apply_of_ne_of_ne h1a h1b, Equiv.swap_apply_right] using
                (Fin.lt_def.mpr h1lt_a)
            · simpa [τ, Equiv.swap_apply_of_ne_of_ne h1a h1b, Equiv.swap_apply_of_ne_of_ne h2a h2b] using hp.1
    exact Finset.mem_erase.mpr ⟨hne, by simp [S, hlt_tau, hp.2]⟩
  have hinj : Set.InjOn (fun p : Fin k × Fin k => (τ p.1, τ p.2)) T := by
    intro p1 _ p2 _ h
    exact Prod.ext (τ.injective (congrArg Prod.fst h)) (τ.injective (congrArg Prod.snd h))
  calc invCount (y ∘ τ) = T.card := rfl
    _ = (T.image (fun p => (τ p.1, τ p.2))).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (S.erase (a, b)).card := Finset.card_le_card hmap
    _ < S.card := Finset.card_erase_lt_of_mem hmem
    _ = invCount y := rfl

private lemma deriv_eq_at_distinctTimes_of_parity {V : Type} [AddCommGroup V] [Module ℂ V]
    {o : Ops V} {G : Points V} (E : Euclidean o G) (μ : Fin 4)
    (d : Fin 4 → V →ₗ[ℂ] V) (hpar : ∀ v, o.par (d μ v) = d μ (o.par v))
    (hord : ∀ k (i : Fin k) (u : Fin k → V) (y : Fin k → Space), y ∈ ordered k →
      fderiv ℝ (fun z => G k z u) y (Deriv.step i μ) = G k y (Function.update u i (d μ (u i)))) :
    ∀ k (i : Fin k) (u : Fin k → V) (y : Fin k → Space),
      Function.Injective y → Function.Injective (fun j => y j 3) →
      (∀ j, o.par (u j) = u j ∨ o.par (u j) = -u j) →
      fderiv ℝ (fun z => G k z u) y (Deriv.step i μ) = G k y (Function.update u i (d μ (u i))) := by
  intro k
  suffices h : ∀ n : ℕ, ∀ (y : Fin k → Space), invCount y = n →
      Function.Injective y → Function.Injective (fun j => y j 3) →
      ∀ (i : Fin k) (u : Fin k → V),
      (∀ j, o.par (u j) = u j ∨ o.par (u j) = -u j) →
      fderiv ℝ (fun z => G k z u) y (Deriv.step i μ) = G k y (Function.update u i (d μ (u i))) by
    intro i u y hy ht hp
    exact h (invCount y) y rfl hy ht i u hp
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro y hinv hy ht i u hp
    by_cases h0 : invCount y = 0
    · have hy_ord : y ∈ ordered k := by
        intro a b hab
        have hnot : ¬ (y a 3 < y b 3) := by
          intro hlt
          have hmem : (a, b) ∈ Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2 ∧ y p.1 3 < y p.2 3 := by
            simp [hab, hlt]
          have : 0 < invCount y := Finset.card_pos.mpr ⟨(a, b), hmem⟩
          omega
        exact lt_of_le_of_ne (not_lt.mp hnot) (fun heq => hab.ne (ht heq.symm))
      exact hord k i u y hy_ord
    · obtain ⟨a, b, hab, hlt⟩ := exists_adj_inversion (Nat.pos_of_ne_zero h0)
      let τ : Equiv.Perm (Fin k) := Equiv.swap a b
      have hinv_lt : invCount (y ∘ τ) < n := hinv ▸ invCount_swap_adj_lt hab hlt
      have hyτ : Function.Injective (y ∘ τ) := hy.comp τ.injective
      have htτ : Function.Injective (fun j => (y ∘ τ) j 3) := ht.comp τ.injective
      have hpτ : ∀ j, o.par ((u ∘ τ) j) = (u ∘ τ) j ∨ o.par ((u ∘ τ) j) = -(u ∘ τ) j :=
        fun j => hp (τ j)
      have hrec := ih (invCount (y ∘ τ)) hinv_lt (y ∘ τ) rfl hyτ htτ (τ i) (u ∘ τ) hpτ
      have hswap_sign : ∃ ε : ℂ,
          (∀ z, Function.Injective z → G k (z ∘ τ) (u ∘ τ) = ε * G k z u) ∧
          G k (y ∘ τ) (Function.update (u ∘ τ) (τ i) (d μ ((u ∘ τ) (τ i)))) =
            ε * G k y (Function.update u i (d μ (u i))) ∧ ε ≠ 0 := by
        have hupd : Function.update (u ∘ τ) (τ i) (d μ ((u ∘ τ) (τ i))) =
            (Function.update u i (d μ (u i))) ∘ τ := by
          funext j
          by_cases hj : j = τ i
          · subst hj
            have hττ : τ (τ i) = i := Equiv.swap_apply_self a b i
            simp [Function.comp_apply, hττ]
          · have hτj : τ j ≠ i := fun heq => hj (by rw [← heq, Equiv.swap_apply_self])
            simp [Function.comp_apply, hj, hτj]
        rw [hupd]
        have hτ2 : ∀ {α : Type} (w : Fin k → α), (w ∘ τ) ∘ τ = w := fun w => by
          funext j; simp [τ, Function.comp_apply]
        rcases hp a with ha_even | ha_odd
        · refine ⟨1, fun z hz => by simpa [τ] using E.even k a b hab u z hz ha_even, ?_, one_ne_zero⟩
          have ha_even' : o.par (Function.update u i (d μ (u i)) a) = Function.update u i (d μ (u i)) a := by
            by_cases hia : a = i
            · subst hia; simp [hpar, ha_even]
            · simp [hia, ha_even]
          simpa [τ] using E.even k a b hab (Function.update u i (d μ (u i))) y hy ha_even'
        · rcases hp b with hb_even | hb_odd
          · refine ⟨1, fun z hz => ?_, ?_, one_ne_zero⟩
            · have hev := E.even k a b hab (u ∘ τ) (z ∘ τ) (hz.comp τ.injective) (by simpa [τ] using hb_even)
              change G k ((z ∘ τ) ∘ τ) ((u ∘ τ) ∘ τ) = G k (z ∘ τ) (u ∘ τ) at hev
              rw [hτ2 z, hτ2 u] at hev
              simpa using hev.symm
            · have hb_even' : o.par ((Function.update u i (d μ (u i)) ∘ τ) a) =
                  (Function.update u i (d μ (u i)) ∘ τ) a := by
                simp only [Function.comp_apply, τ, Equiv.swap_apply_left]
                by_cases hib : b = i
                · subst hib; simp [hpar, hb_even]
                · simp [hib, hb_even]
              have hev := E.even k a b hab (Function.update u i (d μ (u i)) ∘ τ) (y ∘ τ) hyτ hb_even'
              change G k ((y ∘ τ) ∘ τ) ((Function.update u i (d μ (u i)) ∘ τ) ∘ τ) =
                G k (y ∘ τ) (Function.update u i (d μ (u i)) ∘ τ) at hev
              rw [hτ2 y, hτ2 (Function.update u i (d μ (u i)))] at hev
              simpa using hev.symm
          · refine ⟨-1, fun z hz => by simpa [τ] using E.odd k a b hab u z hz ha_odd hb_odd, ?_, by norm_num⟩
            have ha_odd' : o.par (Function.update u i (d μ (u i)) a) = -Function.update u i (d μ (u i)) a := by
              by_cases hia : a = i
              · subst hia; simp [hpar, ha_odd]
              · simp [hia, ha_odd]
            have hb_odd' : o.par (Function.update u i (d μ (u i)) b) = -Function.update u i (d μ (u i)) b := by
              by_cases hib : b = i
              · subst hib; simp [hpar, hb_odd]
              · simp [hib, hb_odd]
            simpa [τ] using E.odd k a b hab (Function.update u i (d μ (u i))) y hy ha_odd' hb_odd'
      obtain ⟨ε, hε_eq, hε_upd, hε_ne⟩ := hswap_sign
      let L : (Fin k → Space) →L[ℝ] (Fin k → Space) :=
        { toFun := fun z => z ∘ τ
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          cont := continuous_pi fun j => continuous_apply (τ j) }
      have hL_step : L (Deriv.step i μ) = Deriv.step (τ i) μ := by
        funext j
        change Deriv.step i μ (τ j) = Deriv.step (τ i) μ j
        by_cases hj : j = τ i
        · subst hj
          simp [Deriv.step, τ]
        · have hτj : τ j ≠ i := fun heq => hj (by rw [← heq, Equiv.swap_apply_self])
          simp [Deriv.step, hj, hτj]
      have hdiff_τ : DifferentiableAt ℝ (fun z => G k z (u ∘ τ)) (y ∘ τ) :=
        (((E.smooth k (u ∘ τ)).of_le (by simp)).differentiableOn one_ne_zero).differentiableAt
          ((isOpen_injective_sites k).mem_nhds hyτ)
      have hdiff_y : DifferentiableAt ℝ (fun z => G k z u) y :=
        (((E.smooth k u).of_le (by simp)).differentiableOn one_ne_zero).differentiableAt
          ((isOpen_injective_sites k).mem_nhds hy)
      have hcomp : HasFDerivAt (fun z => G k (z ∘ τ) (u ∘ τ))
          ((fderiv ℝ (fun z => G k z (u ∘ τ)) (y ∘ τ)).comp L) y := by
        change HasFDerivAt ((fun z => G k z (u ∘ τ)) ∘ L) _ y
        exact hdiff_τ.hasFDerivAt.comp y L.hasFDerivAt
      have hev_eq : (fun z => G k (z ∘ τ) (u ∘ τ)) =ᶠ[𝓝 y] fun z => ε * G k z u := by
        filter_upwards [(isOpen_injective_sites k).mem_nhds hy] with z hz
        exact hε_eq z hz
      have hmul : HasFDerivAt (fun z => ε * G k z u) (ε • fderiv ℝ (fun z => G k z u) y) y :=
        hdiff_y.hasFDerivAt.const_smul ε
      have hfd_eq := (hcomp.congr_of_eventuallyEq hev_eq.symm).unique hmul
      have happ := congrArg (fun M => M (Deriv.step i μ)) hfd_eq
      simp only [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul,
        hL_step] at happ
      rw [hrec, hε_upd] at happ
      exact mul_left_cancel₀ hε_ne happ.symm

/-- **Main `LabelLaws.derivative` lift from `ordered k` to all injective points.**
If the smeared derivative identity holds on `ordered k` (the exact `TimeOrdered` /
`LatticeLimit` / `CompactDistributions` domain) for a parity-commuting derivative map
`d : Fin 4 → V →ₗ[ℂ] V`, and `G` satisfies `Euclidean o G`, then `LabelLaws.derivative`
(`Deriv.IsDerivative G μ v (d μ v)`) holds on ALL injective configurations `x : Fin k → Space`! -/
theorem isDerivative_of_ordered_smeared_derivative {V : Type} [AddCommGroup V] [Module ℂ V]
    {o : Ops V} {G : Points V} (E : Euclidean o G)
    (d : Fin 4 → V →ₗ[ℂ] V) (hpar : ∀ μ v, o.par (d μ v) = d μ (o.par v))
    (hsmear : ∀ μ k (i : Fin k) (u : Fin k → V) (f : 𝓢(Fin k → Space, ℂ)),
      HasCompactSupport (f : (Fin k → Space) → ℂ) →
      tsupport (f : (Fin k → Space) → ℂ) ⊆ ordered k →
      ∫ y, f y * G k y (Function.update u i (d μ (u i))) =
        -∫ y, partialDeriv (Deriv.step i μ) f y * G k y u) :
    ∀ μ v, Deriv.IsDerivative G μ v (d μ v) := by
  intro μ v k i u x hx
  have hord : ∀ k' (i' : Fin k') (u' : Fin k' → V) (y : Fin k' → Space), y ∈ ordered k' →
      fderiv ℝ (fun z => G k' z u') y (Deriv.step i' μ) =
        G k' y (Function.update u' i' (d μ (u' i'))) := by
    intro k' i' u' y hy
    have hsub : ordered k' ⊆ {z : Fin k' → Space | Function.Injective z} := by
      intro z hz a b hab
      rcases lt_trichotomy a b with h | h | h
      · exact absurd (hz a b h) (by rw [hab]; exact lt_irrefl _)
      · exact h
      · exact absurd (hz b a h) (by rw [hab]; exact lt_irrefl _)
    have hd := hasDerivAt_of_smeared_derivative_open Deriv.isOpen_decreasing i' μ
      (((E.smooth k' u').of_le (by simp)).mono hsub)
      (((E.smooth k' (Function.update u' i' (d μ (u' i')))).continuousOn).mono hsub)
      (hsmear μ k' i' u') hy
    have hdiff : DifferentiableAt ℝ (fun z => G k' z u') y :=
      (((E.smooth k' u').of_le (by simp)).differentiableOn one_ne_zero).differentiableAt
        ((isOpen_injective_sites k').mem_nhds (hsub hy))
    have hfd_y : HasFDerivAt (fun z => G k' z u') (fderiv ℝ (fun z => G k' z u') y)
        (y + (0 : ℝ) • Deriv.step i' μ) := by
      simpa using hdiff.hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => y + t • Deriv.step i' μ) (Deriv.step i' μ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Deriv.step i' μ)).const_add y
    have hd2 : HasDerivAt (fun t : ℝ => G k' (Function.update y i' (y i' + t • EuclideanSpace.single μ 1)) u')
        (fderiv ℝ (fun z => G k' z u') y (Deriv.step i' μ)) 0 := by
      simpa [update_eq_add_step, Function.comp_def] using hfd_y.comp_hasDerivAt 0 hline
    exact hd2.unique hd
  -- Extend from definite-parity tuples `u'` to arbitrary `u'` by multilinearity of `G`
  have hdt_any : ∀ (u' : Fin k → V) (y : Fin k → Space),
      Function.Injective y → Function.Injective (fun j => y j 3) →
      fderiv ℝ (fun z => G k z u') y (Deriv.step i μ) =
        G k y (Function.update u' i (d μ (u' i))) := by
    have hsplit : ∀ m : ℕ, m ≤ k → ∀ (u' : Fin k → V),
        (∀ j : Fin k, m ≤ j.val → o.par (u' j) = u' j ∨ o.par (u' j) = -u' j) →
        ∀ (y : Fin k → Space), Function.Injective y → Function.Injective (fun j => y j 3) →
        fderiv ℝ (fun z => G k z u') y (Deriv.step i μ) =
          G k y (Function.update u' i (d μ (u' i))) := by
      intro m
      induction m with
      | zero =>
        intro _ u' hp y hy ht
        exact deriv_eq_at_distinctTimes_of_parity E μ d (hpar μ) hord k i u' y hy ht
          (fun j => hp j (Nat.zero_le _))
      | succ m ih =>
        intro hm u' hp y hy ht
        let j0 : Fin k := ⟨m, hm⟩
        let vp : V := ((2 : ℂ)⁻¹) • (u' j0 + o.par (u' j0))
        let vm : V := ((2 : ℂ)⁻¹) • (u' j0 - o.par (u' j0))
        have hv_sum : u' j0 = vp + vm := by
          dsimp [vp, vm]
          rw [← smul_add]
          have : (u' j0 + o.par (u' j0)) + (u' j0 - o.par (u' j0)) = (2 : ℂ) • u' j0 := by
            rw [two_smul]; abel
          rw [this, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
        have hvp : o.par vp = vp := by
          dsimp [vp]; rw [map_smul, map_add, par_par, add_comm]
        have hvm : o.par vm = -vm := by
          dsimp [vm]; rw [map_smul, map_sub, par_par, ← smul_neg, neg_sub]
        let up : Fin k → V := Function.update u' j0 vp
        let um : Fin k → V := Function.update u' j0 vm
        have hpp : ∀ j : Fin k, m ≤ j.val → o.par (up j) = up j ∨ o.par (up j) = -up j := by
          intro j hj
          by_cases hjj : j = j0
          · subst hjj; left; simpa [up] using hvp
          · have hgt : m + 1 ≤ j.val := by
              have : j.val ≠ m := fun h => hjj (Fin.ext h)
              omega
            simpa [up, hjj] using hp j hgt
        have hpm : ∀ j : Fin k, m ≤ j.val → o.par (um j) = um j ∨ o.par (um j) = -um j := by
          intro j hj
          by_cases hjj : j = j0
          · subst hjj; right; simpa [um] using hvm
          · have hgt : m + 1 ≤ j.val := by
              have : j.val ≠ m := fun h => hjj (Fin.ext h)
              omega
            simpa [um, hjj] using hp j hgt
        have hrec_p := ih (Nat.le_of_succ_le hm) up hpp y hy ht
        have hrec_m := ih (Nat.le_of_succ_le hm) um hpm y hy ht
        have hG_add : ∀ z : Fin k → Space, G k z u' = G k z up + G k z um := fun z => by
          have h1 : u' = Function.update u' j0 (vp + vm) := by
            funext j
            by_cases hjj : j = j0
            · subst hjj; simp [hv_sum]
            · simp [hjj]
          conv_lhs => rw [h1]
          exact (G k z).map_update_add u' j0 vp vm
        have hG_upd_add :
            G k y (Function.update u' i (d μ (u' i))) =
              G k y (Function.update up i (d μ (up i))) +
              G k y (Function.update um i (d μ (um i))) := by
          by_cases hij : i = j0
          · rw [hij]
            have h1 : Function.update u' j0 (d μ (u' j0)) =
                Function.update u' j0 (d μ vp + d μ vm) := by
              rw [hv_sum, map_add]
            have h2 : Function.update up j0 (d μ (up j0)) = Function.update u' j0 (d μ vp) := by
              simp [up]
            have h3 : Function.update um j0 (d μ (um j0)) = Function.update u' j0 (d μ vm) := by
              simp [um]
            rw [h1, h2, h3]
            exact (G k y).map_update_add u' j0 (d μ vp) (d μ vm)
          · have h1 : Function.update u' i (d μ (u' i)) =
                Function.update (Function.update u' i (d μ (u' i))) j0 (vp + vm) := by
              funext j
              by_cases hjj : j = j0
              · subst hjj; simp [Ne.symm hij, hv_sum]
              · simp [hjj]
            have h2 : Function.update up i (d μ (up i)) =
                Function.update (Function.update u' i (d μ (u' i))) j0 vp := by
              funext j
              by_cases hjj : j = j0
              · subst hjj; simp [up, Ne.symm hij]
              · by_cases hji : j = i
                · subst hji; simp [up, hjj]
                · simp [up, hjj, hji]
            have h3 : Function.update um i (d μ (um i)) =
                Function.update (Function.update u' i (d μ (u' i))) j0 vm := by
              funext j
              by_cases hjj : j = j0
              · subst hjj; simp [um, Ne.symm hij]
              · by_cases hji : j = i
                · subst hji; simp [um, hjj]
                · simp [um, hjj, hji]
            rw [h1, h2, h3]
            exact (G k y).map_update_add (Function.update u' i (d μ (u' i))) j0 vp vm
        have hdp : DifferentiableAt ℝ (fun z => G k z up) y :=
          (((E.smooth k up).of_le (by simp)).differentiableOn one_ne_zero).differentiableAt
            ((isOpen_injective_sites k).mem_nhds hy)
        have hdm : DifferentiableAt ℝ (fun z => G k z um) y :=
          (((E.smooth k um).of_le (by simp)).differentiableOn one_ne_zero).differentiableAt
            ((isOpen_injective_sites k).mem_nhds hy)
        have hfd_add : fderiv ℝ (fun z => G k z u') y =
            fderiv ℝ (fun z => G k z up) y + fderiv ℝ (fun z => G k z um) y := by
          have heq : (fun z => G k z u') = (fun z => G k z up) + (fun z => G k z um) :=
            funext hG_add
          rw [heq]
          exact fderiv_add hdp hdm
        rw [hfd_add, add_apply, hrec_p, hrec_m, hG_upd_add]
    intro u' y hy ht
    exact hsplit k le_rfl u' (fun j hj => False.elim (not_lt_of_ge hj j.isLt)) y hy ht
  -- Extend from distinct times to all injective `x` by continuity on `{y | Function.Injective y}`
  let u0 : Fin k → V := Function.update u i v
  have hu0_upd : Function.update u0 i (d μ (u0 i)) = Function.update u i (d μ v) := by
    simp [u0]
  have hcont_lhs : ContinuousOn (fun z => fderiv ℝ (fun w => G k w u0) z (Deriv.step i μ))
      {z | Function.Injective z} := by
    have hcd1 : ContDiffOn ℝ 1 (fun w => G k w u0) {z | Function.Injective z} :=
      (E.smooth k u0).of_le (by simp)
    have hfd_cont : ContinuousOn (fderiv ℝ (fun w => G k w u0)) {z | Function.Injective z} := by
      intro z hz
      have hcdAt : ContDiffAt ℝ 1 (fun w => G k w u0) z :=
        hcd1.contDiffAt ((isOpen_injective_sites k).mem_nhds hz)
      exact (hcdAt.continuousAt_fderiv one_ne_zero).continuousWithinAt
    exact hfd_cont.clm_apply continuousOn_const
  have hcont_rhs : ContinuousOn (fun z => G k z (Function.update u i (d μ v)))
      {z | Function.Injective z} :=
    (E.smooth k (Function.update u i (d μ v))).continuousOn
  have hclosed_eq :
      fderiv ℝ (fun w => G k w u0) x (Deriv.step i μ) = G k x (Function.update u i (d μ v)) := by
    have hcl := distinctTimes_closure hx
    rw [mem_closure_iff_seq_limit] at hcl
    obtain ⟨ys, hys_mem, hys_lim⟩ := hcl
    have hlim_l : Tendsto (fun n => fderiv ℝ (fun w => G k w u0) (ys n) (Deriv.step i μ)) atTop
        (𝓝 (fderiv ℝ (fun w => G k w u0) x (Deriv.step i μ))) :=
      (hcont_lhs.continuousAt ((isOpen_injective_sites k).mem_nhds hx)).tendsto.comp hys_lim
    have hlim_r : Tendsto (fun n => G k (ys n) (Function.update u i (d μ v))) atTop
        (𝓝 (G k x (Function.update u i (d μ v)))) :=
      (hcont_rhs.continuousAt ((isOpen_injective_sites k).mem_nhds hx)).tendsto.comp hys_lim
    have hseq_eq : ∀ n, fderiv ℝ (fun w => G k w u0) (ys n) (Deriv.step i μ) =
        G k (ys n) (Function.update u i (d μ v)) := fun n => by
      rw [← hu0_upd]
      exact hdt_any u0 (ys n) (hys_mem n).1 (hys_mem n).2
    exact tendsto_nhds_unique (hlim_l.congr hseq_eq) hlim_r
  have hdiff_x : DifferentiableAt ℝ (fun w => G k w u0) x :=
    (((E.smooth k u0).of_le (by simp)).differentiableOn one_ne_zero).differentiableAt
      ((isOpen_injective_sites k).mem_nhds hx)
  have hfd_x : HasFDerivAt (fun w => G k w u0) (fderiv ℝ (fun w => G k w u0) x)
      (x + (0 : ℝ) • Deriv.step i μ) := by
    simpa using hdiff_x.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => x + t • Deriv.step i μ) (Deriv.step i μ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Deriv.step i μ)).const_add x
  have hfinal := hfd_x.comp_hasDerivAt 0 hline
  rw [hclosed_eq] at hfinal
  simpa [u0, update_eq_add_step, Function.comp_def] using hfinal

end
end TargetExactClauses
