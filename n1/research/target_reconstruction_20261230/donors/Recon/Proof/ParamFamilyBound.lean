import Recon.Proof.ExpFactor
import Recon.Proof.ParamFamilyInt

/-! # Bounds of the integrals, and of their differences, in all seminorms

`l` is a filter on the parameters, `(m, c) → (m₀, c₀)` along `l`, and the real part of the exponent is at most `C` for `d` in `K` and `p` in `A`. -/

noncomputable section

open scoped ContDiff Topology

open MeasureTheory Filter Complex

namespace Recon.Param

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- `Finset.sum_apply` for one codomain; the instance search is then short. -/
theorem sum_at {ι A B : Type*} [AddCommMonoid B] (s : Finset ι) (F : ι → A → B) (x : A) : (∑ j ∈ s, F j) x = ∑ j ∈ s, F j x := Finset.sum_apply x s F

/-- One more derivative, if the first one is a finite sum of functions times fixed covectors. -/
theorem norm_succ_le {ι : Type} [Fintype ι] {g : V → ℂ} {f : ι → V → ℂ} {a : ι → V →L[ℝ] ℂ} (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (hg : ∀ p, HasFDerivAt g (∑ j, f j p • a j) p) (n : ℕ) (p : V) :
    ‖iteratedFDeriv ℝ (n + 1) g p‖ ≤ ∑ j, ‖a j‖ * ‖iteratedFDeriv ℝ n (f j) p‖ := by
  let M (j : ι) : ℂ →L[ℝ] V →L[ℝ] ℂ := (ContinuousLinearMap.lsmul ℝ ℂ).flip (a j)
  have hM (j : ι) : ‖M j‖ ≤ ‖a j‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => by
    change ‖z • a j‖ ≤ _
    exact (norm_smul_le z (a j)).trans (mul_comm _ _).le
  have c (j : ι) : ContDiff ℝ ∞ (M j ∘ f j) := (M j).contDiff.comp (hf j)
  have e : fderiv ℝ g = fun p => ∑ j, (M j ∘ f j) p := funext fun p => (hg p).fderiv
  rw [← norm_iteratedFDeriv_fderiv, e, iteratedFDeriv_sum fun j _ => (c j).of_le (by exact_mod_cast le_top), sum_at]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [(M j).iteratedFDeriv_comp_left (hf j).contDiffAt (by exact_mod_cast le_top)]
  exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans (mul_le_mul_of_nonneg_right (hM j) (norm_nonneg _))

theorem split_smul (z z' : ℂ) (a a' : V →L[ℝ] ℂ) : (z - z') • a + z' • (a - a') = z • a - z' • a' := by
  ext q
  change (z - z') * a q + z' * (a q - a' q) = z * a q - z' * a' q
  ring

/-- A function `B g`, where `g` decays on the support of `B`. -/
theorem cut_bound {B : V → ℂ} (hB : B.HasTemperateGrowth) (k n : ℕ) : ∃ D ≥ 0, ∃ b : ℕ, ∀ g : V → ℂ, ContDiff ℝ ∞ g → ∀ N ≥ 0,
    (∀ i ≤ n, ∀ p ∈ tsupport B, (1 + ‖p‖) ^ (k + b) * ‖iteratedFDeriv ℝ i g p‖ ≤ N) →
    ∀ p, ‖p‖ ^ k * ‖iteratedFDeriv ℝ n (fun p => B p * g p) p‖ ≤ D * N := by
  obtain ⟨b, D, D0, hD⟩ := hB.norm_iteratedFDeriv_le_uniform n
  refine ⟨2 ^ n * D, by positivity, b, fun g hg N N0 hN p => ?_⟩
  by_cases hp : p ∈ tsupport B
  swap
  · have h0 : iteratedFDeriv ℝ n (fun p => B p * g p) p = 0 := by
      by_contra hne
      refine hp (closure_mono (fun q hq => ?_) (support_iteratedFDeriv_subset (𝕜 := ℝ) n hne))
      exact fun h => hq (by simp [h])
    rw [h0, norm_zero, mul_zero]; positivity
  have t0 : 0 ≤ ‖p‖ := norm_nonneg p
  have h2 : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g p‖ ≤ N / (1 + ‖p‖) ^ (k + b) := fun i hi => by
    rw [le_div_iff₀' (by positivity)]; exact hN i hi p hp
  calc _ ≤ (1 + ‖p‖) ^ k * (2 ^ n * (D * (1 + ‖p‖) ^ b * (N / (1 + ‖p‖) ^ (k + b)))) :=
        mul_le_mul (pow_le_pow_left₀ t0 (by linarith) k) (ExpFactorProof.product_bound hB.1 hg p (fun j hj => hD j hj p) h2)
          (norm_nonneg _) (by positivity)
    _ = _ := by rw [pow_add]; field_simp

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] {X : Type} {l : Filter X} {m : X → W →L[ℝ] V →L[ℝ] ℂ} {c : X → V →L[ℝ] ℂ}
  {m₀ : W →L[ℝ] V →L[ℝ] ℂ} {c₀ : V →L[ℝ] ℂ}

omit [FiniteDimensional ℝ W] in
theorem low {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : V →L[ℝ] E) (inj : ∀ p, T p = 0 → p = 0) :
    ∃ q : ℝ, 0 ≤ q ∧ ∀ p, ‖p‖ ≤ q * ‖T p‖ := by
  obtain ⟨q, -, hq⟩ := LinearMap.exists_antilipschitzWith (T : V →ₗ[ℝ] E) (LinearMap.ker_eq_bot'.mpr inj)
  exact ⟨q, q.2, fun p => by simpa using hq.le_mul_dist p 0⟩

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem lim_m (hm : Tendsto m l (𝓝 m₀)) : Tendsto (fun x => ‖m x - m₀‖) l (𝓝 0) :=
  (tendsto_iff_norm_sub_tendsto_zero (E := W →L[ℝ] V →L[ℝ] ℂ) (f := m) (b := m₀)).mp hm

omit [FiniteDimensional ℝ V] in
theorem lim_c (hc : Tendsto c l (𝓝 c₀)) : Tendsto (fun x => ‖c x - c₀‖) l (𝓝 0) :=
  (tendsto_iff_norm_sub_tendsto_zero (E := V →L[ℝ] ℂ) (f := c) (b := c₀)).mp hc

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem lim_coef {r : ℕ} (b : Module.Basis (Fin r) ℝ W) (hm : Tendsto m l (𝓝 m₀)) (hc : Tendsto c l (𝓝 c₀)) (j : Option (Fin r)) :
    Tendsto (fun x => coef b (m x) (c x) j) l (𝓝 (coef b m₀ c₀ j)) := by
  cases j with
  | none => exact hc
  | some i => exact ((ContinuousLinearMap.apply ℝ (V →L[ℝ] ℂ) (b i)).continuous.tendsto m₀).comp hm

omit [FiniteDimensional ℝ W] in
/-- The covectors `m(b i, ·)` control `p`, uniformly near `m₀`. -/
theorem inj_near {r : ℕ} (b : Module.Basis (Fin r) ℝ W) (hm : Tendsto m l (𝓝 m₀)) (inj : ∀ p, (∀ d, m₀ d p = 0) → p = 0) :
    ∃ Q ≥ 0, ∀ᶠ x in l, ∀ p, ‖p‖ ≤ Q * ∑ i, ‖m x (b i) p‖ := by
  let at' (u : W →L[ℝ] V →L[ℝ] ℂ) (p : V) : W →L[ℝ] ℂ := (ContinuousLinearMap.apply ℝ ℂ p).comp u
  obtain ⟨q, q0, hq⟩ := low (ContinuousLinearMap.pi fun i => m₀ (b i)) fun p hp => inj p fun d => by
    have h1 (i) : m₀ (b i) p = 0 := congrFun hp i
    have h2 : at' m₀ p d = 0 := by
      rw [← b.sum_repr d, map_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [map_smul]; exact (congrArg _ (h1 i)).trans (smul_zero _)
    exact h2
  let Y : ℝ := ∑ i, ‖b i‖
  have Y0 : 0 ≤ Y := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h0 : Tendsto (fun x => q * (‖m x - m₀‖ * Y)) l (𝓝 0) := by simpa using ((lim_m hm).mul_const Y).const_mul q
  refine ⟨2 * q, by positivity, ?_⟩
  filter_upwards [h0.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with x hx p
  have h1 (i) : ‖m₀ (b i) p‖ ≤ ‖m x (b i) p‖ + ‖m x - m₀‖ * ‖b i‖ * ‖p‖ := by
    have e : m₀ (b i) p = m x (b i) p - (m x - m₀) (b i) p := by simp only [_root_.sub_apply]; ring
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add_right ((m x - m₀).le_opNorm₂ (b i) p) _)
  have h2 : ‖(ContinuousLinearMap.pi fun i => m₀ (b i)) p‖ ≤ ∑ i, ‖m x (b i) p‖ + ‖m x - m₀‖ * Y * ‖p‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    refine (h1 i).trans (add_le_add (Finset.single_le_sum (f := fun i => ‖m x (b i) p‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)) ?_)
    have := Finset.single_le_sum (f := fun i => ‖b i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    gcongr
  have h3 := (hq p).trans (mul_le_mul_of_nonneg_left h2 q0)
  have h4 := mul_le_mul_of_nonneg_right hx (norm_nonneg p)
  linarith

variable [MeasurableSpace W] [BorelSpace W] (μ : Measure W) [μ.IsAddHaarMeasure] {K : Set W} (hK : IsCompact K) {A : Set V} {C : ℝ}

include hK

/-- Decay without derivatives: each power of `p` costs one integration by parts. -/
theorem bdd_zero (hm : Tendsto m l (𝓝 m₀)) (inj : ∀ p, (∀ d, m₀ d p = 0) → p = 0)
    (hC : ∀ᶠ x in l, ∀ d ∈ K, ∀ p ∈ A, (m x d p + c x p).re ≤ C) (k : ℕ) {h : W → ℂ} (hh : Good K h) :
    ∃ M ≥ 0, ∀ᶠ x in l, ∀ p ∈ A, (1 + ‖p‖) ^ k * ‖F μ (m x) (c x) h p‖ ≤ M := by
  induction k generalizing h with
  | zero =>
    refine ⟨Real.exp C * ∫ d, ‖h d‖ ∂μ, mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => norm_nonneg _), ?_⟩
    filter_upwards [hC] with x hx p hp
    rw [pow_zero, one_mul]
    exact F_bound μ hK _ _ hh fun d hd => hx d hd p hp
  | succ k ih =>
    let b := Module.finBasis ℝ W
    obtain ⟨Q, Q0, hQ⟩ := inj_near b hm inj
    obtain ⟨M, M0, hM⟩ := ih hh
    choose N N0 hN using fun i => ih (hh.der (b i))
    refine ⟨M + Q * ∑ i, N i, by have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => N0 i; positivity, ?_⟩
    filter_upwards [hQ, hM, eventually_all.mpr hN] with x h1 h2 h3 p hp
    have e : (∑ i, ‖m x (b i) p‖) * ‖F μ (m x) (c x) h p‖ = ∑ i, ‖F μ (m x) (c x) (fun d => fderiv ℝ h d (b i)) p‖ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [← norm_mul, F_parts μ hK _ _ hh, norm_neg]
    calc _ = (1 + ‖p‖) ^ k * ‖F μ (m x) (c x) h p‖ + (1 + ‖p‖) ^ k * (‖p‖ * ‖F μ (m x) (c x) h p‖) := by ring
      _ ≤ (1 + ‖p‖) ^ k * ‖F μ (m x) (c x) h p‖ + (1 + ‖p‖) ^ k * ((Q * ∑ i, ‖m x (b i) p‖) * ‖F μ (m x) (c x) h p‖) := by
          have := h1 p; gcongr
      _ = (1 + ‖p‖) ^ k * ‖F μ (m x) (c x) h p‖ + Q * ∑ i, (1 + ‖p‖) ^ k * ‖F μ (m x) (c x) (fun d => fderiv ℝ h d (b i)) p‖ := by
          rw [mul_assoc Q, e, ← Finset.mul_sum]; ring
      _ ≤ _ := add_le_add (h2 p hp) (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h3 i p hp) Q0)

/-- Decay of all derivatives. -/
theorem bdd (hm : Tendsto m l (𝓝 m₀)) (hc : Tendsto c l (𝓝 c₀)) (inj : ∀ p, (∀ d, m₀ d p = 0) → p = 0)
    (hC : ∀ᶠ x in l, ∀ d ∈ K, ∀ p ∈ A, (m x d p + c x p).re ≤ C) (k n : ℕ) {h : W → ℂ} (hh : Good K h) :
    ∃ M ≥ 0, ∀ᶠ x in l, ∀ p ∈ A, (1 + ‖p‖) ^ k * ‖iteratedFDeriv ℝ n (F μ (m x) (c x) h) p‖ ≤ M := by
  induction n generalizing h with
  | zero => simpa only [norm_iteratedFDeriv_zero] using bdd_zero μ hK hm inj hC k hh
  | succ n ih =>
    let b := Module.finBasis ℝ W
    choose N N0 hN using fun j => ih (hh.part b j)
    have ha := lim_coef b hm hc
    refine ⟨∑ j, (‖coef b m₀ c₀ j‖ + 1) * N j, Finset.sum_nonneg fun j _ => by have := N0 j; positivity, ?_⟩
    filter_upwards [eventually_all.mpr hN, eventually_all.mpr fun j => (ha j).norm.eventually_le_const (lt_add_one _)] with x h1 h2 p hp
    calc _ ≤ (1 + ‖p‖) ^ k * ∑ j, ‖coef b (m x) (c x) j‖ * ‖iteratedFDeriv ℝ n (F μ (m x) (c x) (part b h j)) p‖ :=
          mul_le_mul_of_nonneg_left (norm_succ_le (fun j => F_contDiff μ hK _ _ (hh.part b j)) (F_sum μ hK _ _ b hh) n p) (by positivity)
      _ = ∑ j, ‖coef b (m x) (c x) j‖ * ((1 + ‖p‖) ^ k * ‖iteratedFDeriv ℝ n (F μ (m x) (c x) (part b h j)) p‖) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ _ := Finset.sum_le_sum fun j _ => mul_le_mul (h2 j) (h1 j p hp) (by positivity) (by positivity)

/-- The same for one pair. -/
theorem bdd_one (inj : ∀ p, (∀ d, m₀ d p = 0) → p = 0) (hC₀ : ∀ d ∈ K, ∀ p ∈ A, (m₀ d p + c₀ p).re ≤ C) (k n : ℕ) {h : W → ℂ} (hh : Good K h) :
    ∃ M ≥ 0, ∀ p ∈ A, (1 + ‖p‖) ^ k * ‖iteratedFDeriv ℝ n (F μ m₀ c₀ h) p‖ ≤ M := by
  obtain ⟨M, M0, hM⟩ := bdd μ hK (l := pure ()) (m := fun _ => m₀) (c := fun _ => c₀) tendsto_const_nhds tendsto_const_nhds inj
    (eventually_pure.mpr hC₀) k n hh
  exact ⟨M, M0, eventually_pure.mp hM⟩

/-- The differences go to zero, without derivatives: a small factor `1 + |p|` and any decay. -/
theorem nul_zero (hm : Tendsto m l (𝓝 m₀)) (hc : Tendsto c l (𝓝 c₀)) (inj : ∀ p, (∀ d, m₀ d p = 0) → p = 0)
    (hC : ∀ᶠ x in l, ∀ d ∈ K, ∀ p ∈ A, (m x d p + c x p).re ≤ C) (hC₀ : ∀ d ∈ K, ∀ p ∈ A, (m₀ d p + c₀ p).re ≤ C)
    (k : ℕ) {h : W → ℂ} (hh : Good K h) :
    ∃ η : X → ℝ, (∀ x, 0 ≤ η x) ∧ Tendsto η l (𝓝 0) ∧
      ∀ᶠ x in l, ∀ p ∈ A, (1 + ‖p‖) ^ k * ‖F μ (m x) (c x) h p - F μ m₀ c₀ h p‖ ≤ η x := by
  obtain ⟨M, M0, hM⟩ := bdd_zero μ hK hm inj hC (2 * k + 1) hh
  obtain ⟨N, N0, hN⟩ := bdd_one μ hK inj hC₀ (2 * k + 1) 0 hh
  simp only [norm_iteratedFDeriv_zero] at hN
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  let J : ℝ := Real.exp C * ∫ d, ‖h d‖ ∂μ
  have J0 : 0 ≤ J := mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => norm_nonneg _)
  let δ : X → ℝ := fun x => J * (‖m x - m₀‖ * |R| + ‖c x - c₀‖)
  have hδ : Tendsto (fun x => √((M + N) * δ x)) l (𝓝 0) := by
    have := (((((lim_m hm).mul_const |R|).add (lim_c hc)).const_mul J).const_mul
      (M + N)).sqrt
    simpa using this
  refine ⟨_, fun x => Real.sqrt_nonneg _, hδ, ?_⟩
  filter_upwards [hM, hC] with x h1 h2 p hp
  have h3 : ‖F μ (m x) (c x) h p - F μ m₀ c₀ h p‖ ≤ δ x * (1 + ‖p‖) :=
    (F_sub_bound μ hK _ _ hh (fun d hd => h2 d hd p hp) (fun d hd => hC₀ d hd p hp) fun d hd => (hR d hd).trans (le_abs_self R)).trans
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have h4 : (1 + ‖p‖) ^ (2 * k + 1) * ‖F μ (m x) (c x) h p - F μ m₀ c₀ h p‖ ≤ M + N :=
    (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans ((mul_add _ _ _).trans_le (add_le_add (h1 p hp) (hN p hp)))
  set z := ‖F μ (m x) (c x) h p - F μ m₀ c₀ h p‖
  have z0 : 0 ≤ z := norm_nonneg _
  have y0 : 0 ≤ δ x := mul_nonneg J0 (by positivity)
  refine Real.le_sqrt_of_sq_le ?_
  generalize δ x = y at h3 y0 ⊢
  clear_value z
  calc _ = (1 + ‖p‖) ^ (2 * k) * z * z := by ring
    _ ≤ (1 + ‖p‖) ^ (2 * k) * z * (y * (1 + ‖p‖)) := by gcongr
    _ = ((1 + ‖p‖) ^ (2 * k + 1) * z) * y := by ring
    _ ≤ (M + N) * y := mul_le_mul_of_nonneg_right h4 y0

/-- The differences go to zero with all derivatives. -/
theorem nul (hm : Tendsto m l (𝓝 m₀)) (hc : Tendsto c l (𝓝 c₀)) (inj : ∀ p, (∀ d, m₀ d p = 0) → p = 0)
    (hC : ∀ᶠ x in l, ∀ d ∈ K, ∀ p ∈ A, (m x d p + c x p).re ≤ C) (hC₀ : ∀ d ∈ K, ∀ p ∈ A, (m₀ d p + c₀ p).re ≤ C)
    (k n : ℕ) {h : W → ℂ} (hh : Good K h) :
    ∃ η : X → ℝ, (∀ x, 0 ≤ η x) ∧ Tendsto η l (𝓝 0) ∧
      ∀ᶠ x in l, ∀ p ∈ A, (1 + ‖p‖) ^ k * ‖iteratedFDeriv ℝ n (fun p => F μ (m x) (c x) h p - F μ m₀ c₀ h p) p‖ ≤ η x := by
  induction n generalizing h with
  | zero => simpa only [norm_iteratedFDeriv_zero] using nul_zero μ hK hm hc inj hC hC₀ k hh
  | succ n ih =>
    let b := Module.finBasis ℝ W
    choose η η0 hη hN using fun j => ih (hh.part b j)
    choose M M0 hM using fun j => bdd_one μ hK inj hC₀ k n (hh.part b j)
    have ha := lim_coef b hm hc
    refine ⟨fun x => ∑ j, ‖coef b (m x) (c x) j‖ * η j x + ∑ j, ‖coef b (m x) (c x) j - coef b m₀ c₀ j‖ * M j, fun x => ?_, ?_, ?_⟩
    · exact add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (η0 j x))
        (Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (M0 j))
    · have := (tendsto_finsetSum Finset.univ fun j _ => (ha j).norm.mul (hη j)).add
        (tendsto_finsetSum Finset.univ fun j _ => (lim_c (ha j)).mul_const (M j))
      simpa using this
    filter_upwards [eventually_all.mpr hN] with x h1 p hp
    let f : Option (Fin _) ⊕ Option (Fin _) → V → ℂ :=
      Sum.elim (fun j p => F μ (m x) (c x) (part b h j) p - F μ m₀ c₀ (part b h j) p) fun j => F μ m₀ c₀ (part b h j)
    let a : Option (Fin _) ⊕ Option (Fin _) → V →L[ℝ] ℂ := Sum.elim (coef b (m x) (c x)) fun j => coef b (m x) (c x) j - coef b m₀ c₀ j
    have hf : ∀ j, ContDiff ℝ ∞ (f j) := by
      rintro (j | j)
      · exact (F_contDiff μ hK _ _ (hh.part b j)).sub (F_contDiff μ hK _ _ (hh.part b j))
      · exact F_contDiff μ hK _ _ (hh.part b j)
    have hg (p : V) : HasFDerivAt (fun p => F μ (m x) (c x) h p - F μ m₀ c₀ h p) (∑ j, f j p • a j) p := by
      refine ((F_sum μ hK (m x) (c x) b hh p).sub (F_sum μ hK m₀ c₀ b hh p)).congr_fderiv ?_
      symm
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact split_smul _ _ _ _
    have h5 := mul_le_mul_of_nonneg_left (norm_succ_le hf hg n p) (by positivity : 0 ≤ (1 + ‖p‖) ^ k)
    rw [Fintype.sum_sum_type, mul_add, Finset.mul_sum, Finset.mul_sum] at h5
    refine h5.trans (add_le_add (Finset.sum_le_sum fun j _ => ?_) (Finset.sum_le_sum fun j _ => ?_)) <;> rw [mul_left_comm]
    · exact mul_le_mul_of_nonneg_left (h1 j p hp) (norm_nonneg _)
    · exact mul_le_mul_of_nonneg_left (hM j p hp) (norm_nonneg _)

end Recon.Param
