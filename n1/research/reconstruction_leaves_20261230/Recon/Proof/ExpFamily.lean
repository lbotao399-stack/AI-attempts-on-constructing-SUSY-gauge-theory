import Recon.Stmt.Tube

/-! # `l ↦ B e^l` is a holomorphic family of Schwartz functions

`ExpFactor` is used at `l₀` with `g = 1`, `h`, `e^h - 1` and `e^h - 1 - h`. -/

noncomputable section

open scoped ContDiff SchwartzMap Topology
open Filter Complex Asymptotics

namespace Recon.ExpFam

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ## Growth of the four functions `g` -/

/-- All derivatives of the smooth function `g` are at most `K (1 + |p|)^a e^{r|p|}`. -/
def Grows (r : ℝ) (a : ℕ) (K : ℝ) (g : V → ℂ) : Prop :=
  ContDiff ℝ ∞ g ∧ ∀ i p, ‖iteratedFDeriv ℝ i g p‖ ≤ K * (1 + ‖p‖) ^ a * Real.exp (r * ‖p‖)

/-- If `dg = f h` with a fixed linear `h`, then the derivatives of `g` are those of `f`, times `|h|`. -/
theorem norm_succ_le {f g : V → ℂ} {h : V →L[ℝ] ℂ} (hf : ContDiff ℝ ∞ f) (hg : ∀ x, HasFDerivAt g (f x • h) x) (i : ℕ) (x : V) :
    ‖iteratedFDeriv ℝ (i + 1) g x‖ ≤ ‖h‖ * ‖iteratedFDeriv ℝ i f x‖ := by
  let M : ℂ →L[ℝ] V →L[ℝ] ℂ := (ContinuousLinearMap.lsmul ℝ ℂ).flip h
  have hM : ‖M‖ ≤ ‖h‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => by
    change ‖z • h‖ ≤ _
    exact (norm_smul_le z h).trans (mul_comm _ _).le
  have e : fderiv ℝ g = M ∘ f := funext fun x => (hg x).fderiv
  rw [← norm_iteratedFDeriv_fderiv, e, M.iteratedFDeriv_comp_left hf.contDiffAt (by exact_mod_cast le_top)]
  exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))

theorem grows_one {r : ℝ} (hr : 0 < r) : Grows r 0 1 fun _ : V => (1 : ℂ) := by
  refine ⟨contDiff_const, fun i p => ?_⟩
  have h1 : 1 ≤ Real.exp (r * ‖p‖) := Real.one_le_exp (by positivity)
  rcases i with _ | i
  · simpa using h1
  · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i)]
    simp only [Pi.zero_apply, norm_zero]; positivity

/-- From a bound of `f` one gets the bound of `g`, if `dg = f h` and `g` itself is bounded. -/
theorem Grows.step {r K K' : ℝ} {a : ℕ} {f g : V → ℂ} {h : V →L[ℝ] ℂ} (hf : Grows r a K f) (hg : ContDiff ℝ ∞ g)
    (hd : ∀ x, HasFDerivAt g (f x • h) x) (h0 : ∀ p, ‖g p‖ ≤ K' * (1 + ‖p‖) ^ (a + 1) * Real.exp (r * ‖p‖)) (hK : ‖h‖ * K ≤ K') (K0 : 0 ≤ K') :
    Grows r (a + 1) K' g := by
  refine ⟨hg, fun i p => ?_⟩
  rcases i with _ | i
  · simpa using h0 p
  have h1 : (1 + ‖p‖) ^ a ≤ (1 + ‖p‖) ^ (a + 1) := pow_le_pow_right₀ (by linarith [norm_nonneg p]) (Nat.le_succ a)
  calc _ ≤ ‖h‖ * ‖iteratedFDeriv ℝ i f p‖ := norm_succ_le hf.1 hd i p
    _ ≤ ‖h‖ * (K * (1 + ‖p‖) ^ a * Real.exp (r * ‖p‖)) := mul_le_mul_of_nonneg_left (hf.2 i p) (norm_nonneg _)
    _ = ‖h‖ * K * (1 + ‖p‖) ^ a * Real.exp (r * ‖p‖) := by ring
    _ ≤ K' * (1 + ‖p‖) ^ (a + 1) * Real.exp (r * ‖p‖) := by gcongr

theorem grows_linear {r : ℝ} (hr : 0 < r) (h : V →L[ℝ] ℂ) : Grows r 1 ‖h‖ h := by
  refine (grows_one hr).step h.contDiff (fun x => by simpa using h.hasFDerivAt) (fun p => ?_) (by simp) (norm_nonneg _)
  have h1 : 1 ≤ Real.exp (r * ‖p‖) := Real.one_le_exp (by positivity)
  calc ‖h p‖ ≤ ‖h‖ * ‖p‖ := h.le_opNorm p
    _ ≤ ‖h‖ * (1 + ‖p‖) ^ (0 + 1) * 1 := by rw [zero_add, pow_one, mul_one]; gcongr; linarith
    _ ≤ _ := by gcongr

theorem exp_apply_le {r : ℝ} {h : V →L[ℝ] ℂ} (hh : ‖h‖ ≤ r) (p : V) : Real.exp ‖h p‖ ≤ Real.exp (r * ‖p‖) :=
  Real.exp_le_exp.mpr ((h.le_opNorm p).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _)))

theorem hasFDerivAt_exp (h : V →L[ℝ] ℂ) (x : V) : HasFDerivAt (fun p => cexp (h p)) (cexp (h x) • h) x := h.hasFDerivAt.cexp

theorem contDiff_exp (h : V →L[ℝ] ℂ) : ContDiff ℝ ∞ fun p => cexp (h p) := h.contDiff.cexp

theorem grows_exp {r : ℝ} {h : V →L[ℝ] ℂ} (hh : ‖h‖ ≤ r) (h1 : ‖h‖ ≤ 1) : Grows r 0 1 fun p => cexp (h p) := by
  refine ⟨contDiff_exp h, fun i p => ?_⟩
  induction i with
  | zero => simpa using (Complex.norm_exp_le_exp_norm _).trans (exp_apply_le hh p)
  | succ i ih =>
    calc _ ≤ ‖h‖ * ‖iteratedFDeriv ℝ i (fun p => cexp (h p)) p‖ := norm_succ_le (contDiff_exp h) (hasFDerivAt_exp h) i p
      _ ≤ 1 * ‖iteratedFDeriv ℝ i (fun p => cexp (h p)) p‖ := by gcongr
      _ ≤ _ := by rw [one_mul]; exact ih

theorem rest_le {r : ℝ} {h : V →L[ℝ] ℂ} (hh : ‖h‖ ≤ r) (n : ℕ) (p : V) :
    ‖h p‖ ^ n * Real.exp ‖h p‖ ≤ ‖h‖ ^ n * (1 + ‖p‖) ^ n * Real.exp (r * ‖p‖) := by
  have h1 : ‖h p‖ ≤ ‖h‖ * (1 + ‖p‖) := (h.le_opNorm p).trans (by gcongr; linarith)
  rw [← mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 n) (exp_apply_le hh p) (Real.exp_pos _).le (by positivity)

theorem grows_first {r : ℝ} {h : V →L[ℝ] ℂ} (hh : ‖h‖ ≤ r) (h1 : ‖h‖ ≤ 1) : Grows r 1 ‖h‖ fun p => cexp (h p) - 1 := by
  refine (grows_exp hh h1).step ((contDiff_exp h).sub contDiff_const) (fun x => (hasFDerivAt_exp h x).sub_const 1) (fun p => ?_) (by simp)
    (norm_nonneg _)
  have := (Complex.norm_exp_sub_sum_le_norm_mul_exp (h p) 1).trans (rest_le hh 1 p)
  simpa using this

theorem grows_second {r : ℝ} {h : V →L[ℝ] ℂ} (hh : ‖h‖ ≤ r) (h1 : ‖h‖ ≤ 1) : Grows r 2 (‖h‖ ^ 2) fun p => cexp (h p) - 1 - h p := by
  refine (grows_first hh h1).step (((contDiff_exp h).sub contDiff_const).sub h.contDiff) (fun x => ?_) (fun p => ?_) (by rw [sq])
    (by positivity)
  · convert ((hasFDerivAt_exp h x).sub_const 1).sub h.hasFDerivAt using 1
    ext v; simp [sub_mul]
  · have := (Complex.norm_exp_sub_sum_le_norm_mul_exp (h p) 2).trans (rest_le hh 2 p)
    simpa [Finset.sum_range_succ, sub_sub] using this

/-! ## Schwartz functions -/

/-- `ExpFactor` at one exponent, as a statement about Schwartz functions. -/
theorem factor [FiniteDimensional ℝ V] (H : ExpFactor) {B : V → ℂ} (hB : B.HasTemperateGrowth) {l₀ : V →L[ℝ] ℂ} (hl : l₀ ∈ Decaying B) :
    ∃ r > 0, ∃ M : ℕ → ℕ → ℕ → ℝ, ∀ (a : ℕ) (K : ℝ) (g : V → ℂ), Grows r a K g →
      (∃ f : 𝓢(V, ℂ), ∀ p, f p = B p * g p * cexp (l₀ p)) ∧
      ∀ f : 𝓢(V, ℂ), (∀ p, f p = B p * g p * cexp (l₀ p)) → ∀ k n, SchwartzMap.seminorm ℂ k n f ≤ M a k n * K := by
  obtain ⟨r, hr, h⟩ := H V B hB l₀ hl
  choose M hM using h
  refine ⟨r, hr, M, fun a K g hg => ?_⟩
  have key := fun k n => hM a k n g K hg.1 fun i _ p => hg.2 i p
  refine ⟨⟨⟨fun p => B p * g p * cexp (l₀ p), (hB.1.mul hg.1).mul (contDiff_exp l₀), fun k n => ⟨_, key k n⟩⟩, fun p => rfl⟩, fun f hf k n => ?_⟩
  have e : (f : V → ℂ) = fun p => B p * g p * cexp (l₀ p) := funext hf
  refine SchwartzMap.seminorm_le_bound ℂ k n f ((by positivity : (0 : ℝ) ≤ _).trans (key k n 0)) fun p => ?_
  rw [e]; exact key k n p

/-- A continuous functional is bounded on all Schwartz functions whose seminorms are at most `M k n * K`, linearly in `K`. -/
theorem functional_bound (w : 𝓢(V, ℂ) →L[ℂ] ℂ) (M : ℕ → ℕ → ℝ) :
    ∃ C : ℝ, ∀ (f : 𝓢(V, ℂ)) (K : ℝ), (∀ k n, SchwartzMap.seminorm ℂ k n f ≤ M k n * K) → ‖w f‖ ≤ C * K := by
  obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ V ℂ) ((normSeminorm ℂ ℂ).comp w.toLinearMap)
    (continuous_norm.comp w.continuous)
  refine ⟨C * ∑ i ∈ s, M i.1 i.2, fun f K hf => ?_⟩
  calc ‖w f‖ ≤ C * (s.sup (schwartzSeminormFamily ℂ V ℂ)) f := hC f
    _ ≤ C * ∑ i ∈ s, M i.1 i.2 * K := by
        refine mul_le_mul_of_nonneg_left ?_ C.2
        refine (Seminorm.finset_sup_le_sum _ s f).trans ?_
        refine (congrFun (map_sum (Seminorm.coeFnAddMonoidHom ℂ 𝓢(V, ℂ)) _ s) f).trans_le ?_
        rw [Finset.sum_apply]
        exact Finset.sum_le_sum fun i _ => hf i.1 i.2
    _ = _ := by rw [← Finset.sum_mul, mul_assoc]

theorem decaying_nhds {B : V → ℂ} {l₀ : V →L[ℝ] ℂ} (hl : l₀ ∈ Decaying B) : Decaying B ∈ 𝓝 l₀ := by
  obtain ⟨c, hc, C, h⟩ := hl
  refine Metric.mem_nhds_iff.mpr ⟨c / 2, by positivity, fun l h1 => ⟨c / 2, by positivity, C, fun p hp => ?_⟩⟩
  rw [mem_ball_iff_norm] at h1
  have h2 : ((l - l₀) p).re ≤ c / 2 * ‖p‖ :=
    (Complex.re_le_norm _).trans (((l - l₀).le_opNorm p).trans (mul_le_mul_of_nonneg_right h1.le (norm_nonneg _)))
  have h3 := h p hp
  simp only [ContinuousLinearMap.sub_apply, Complex.sub_re] at h2
  linarith

end Recon.ExpFam

namespace Recon
open ExpFam

theorem expFamily_of (H : ExpFactor) : ExpFamily := by
  classical
  intro V _ _ _ B hB
  have ex : ∀ l : V →L[ℝ] ℂ, ∃ f : 𝓢(V, ℂ), l ∈ Decaying B → ∀ p, f p = B p * cexp (l p) := fun l => by
    by_cases hl : l ∈ Decaying B
    · obtain ⟨r, hr, M, h⟩ := factor H hB hl
      obtain ⟨f, hf⟩ := (h 0 1 _ (grows_one hr)).1
      exact ⟨f, fun _ p => by rw [hf, mul_one]⟩
    · exact ⟨0, fun h => absurd h hl⟩
  choose E hE using ex
  refine ⟨E, hE, fun l₀ hl => ContinuousAt.continuousWithinAt ?_, fun w l₀ hl => DifferentiableAt.differentiableWithinAt ?_⟩
  all_goals
    obtain ⟨r, hr, M, h⟩ := factor H hB hl
    have near : ∀ᶠ l in 𝓝 l₀, l ∈ Decaying B ∧ ‖l - l₀‖ ≤ r ∧ ‖l - l₀‖ ≤ 1 := by
      have h0 : Tendsto (fun l => ‖l - l₀‖) (𝓝 l₀) (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.mp tendsto_id
      exact (show ∀ᶠ l in 𝓝 l₀, l ∈ Decaying B from decaying_nhds hl).and ((h0.eventually_le_const hr).and (h0.eventually_le_const one_pos))
    have split : ∀ (l : V →L[ℝ] ℂ) p, cexp (l p) = cexp ((l - l₀) p) * cexp (l₀ p) := fun l p => by
      rw [← Complex.exp_add]; simp
  · refine ((schwartz_withSeminorms ℂ V ℂ).tendsto_nhds E (E l₀)).mpr fun i ε hε => ?_
    have h0 : Tendsto (fun l => M 1 i.1 i.2 * ‖l - l₀‖) (𝓝 l₀) (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_id (x := 𝓝 l₀))).const_mul (M 1 i.1 i.2)
    filter_upwards [near, h0.eventually_lt_const hε] with l ⟨hd, h1, h2⟩ h3
    refine ((h 1 _ _ (grows_first h1 h2)).2 (E l - E l₀) (fun p => ?_) i.1 i.2).trans_lt h3
    rw [SchwartzMap.sub_apply, hE l hd, hE l₀ hl, split l]; ring
  · choose D hD using fun k : V →L[ℝ] ℂ => (h 1 _ _ (grows_linear hr k)).1
    obtain ⟨C, hC⟩ := functional_bound w (M 1)
    obtain ⟨C', hC'⟩ := functional_bound w (M 2)
    let L : (V →L[ℝ] ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun k => w (D k)
        map_add' := fun k k' => by
          rw [← map_add]; congr 1; ext p
          simp only [SchwartzMap.add_apply, hD, ContinuousLinearMap.add_apply]; ring
        map_smul' := fun c k => by
          rw [RingHom.id_apply, ← map_smul]; congr 1; ext p
          simp only [SchwartzMap.smul_apply, hD, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring }
    let L' : (V →L[ℝ] ℂ) →L[ℂ] ℂ := L.mkContinuous C fun k => hC (D k) ‖k‖ ((h 1 _ _ (grows_linear hr k)).2 (D k) (hD k))
    suffices hL : HasFDerivAt (fun l => w (E l)) L' l₀ from hL.differentiableAt
    refine HasFDerivAtFilter.of_isLittleO (IsBigO.trans_isLittleO (IsBigO.of_bound C' ?_) (isLittleO_pow_sub_sub l₀ one_lt_two))
    filter_upwards [near] with l ⟨hd, h1, h2⟩
    have e : w (E l) - w (E l₀) - L' (l - l₀) = w (E l - E l₀ - D (l - l₀)) := by
      rw [map_sub w, map_sub w]; rfl
    rw [e, norm_pow, norm_norm]
    refine hC' _ _ ((h 2 _ _ (grows_second h1 h2)).2 _ fun p => ?_)
    rw [SchwartzMap.sub_apply, SchwartzMap.sub_apply, hE l hd, hE l₀ hl, hD, split l]; ring

example : ExpFactor → ExpFamily := expFamily_of

end Recon
