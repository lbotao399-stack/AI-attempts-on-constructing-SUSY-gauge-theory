import SchwartzKernel.Amb
import SchwartzKernel.Atom
import SchwartzKernel.Basic
import SchwartzKernel.Compact
import SchwartzKernel.Integral
import SchwartzKernel.Jets
import SchwartzKernel.Reproduce
import SchwartzKernel.Wave

/-! # Functionals whose derivatives have the same order are continuous functions

Let `S` be a space of linear functionals on the Schwartz functions, all bounded by one seminorm `sn m` (with constants that may differ), and closed under
`L ↦ L ∘ ∂_v`. Then `L (atom g (y, ξ))` decays in `ξ` faster than every power, with a fixed power of the weight (`decay`). So the reproducing formula
converges at a point: `L f_j` has a limit for every sequence of probability densities that shrinks to a point (`exists_limit`). -/

noncomputable section

open scoped ContDiff SchwartzMap Topology InnerProductSpace Real

open MeasureTheory Filter Complex Metric Module

namespace PointForm

open SchwartzKernel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The derivative along `v`, as a linear map. -/
abbrev dir (v : V) : 𝓢(V, ℂ) →ₗ[ℂ] 𝓢(V, ℂ) := (LineDeriv.lineDerivOpCLM ℂ 𝓢(V, ℂ) v : 𝓢(V, ℂ) →L[ℂ] 𝓢(V, ℂ)).toLinearMap

/-- One order for all functionals, and closed under derivatives. -/
structure Tame (m : ℕ) (S : Submodule ℂ (𝓢(V, ℂ) →ₗ[ℂ] ℂ)) : Prop where
  bound : ∀ L ∈ S, ∃ C, 0 ≤ C ∧ ∀ f, ‖L f‖ ≤ C * sn m f
  deriv : ∀ L ∈ S, ∀ v, L ∘ₗ dir v ∈ S

theorem dir_atom (g : 𝓢(V, ℂ)) (a : V × V) (v : V) :
    dir v (atom g a) = atom (dir v g) a + (2 * π * I * (⟪a.2, v⟫_ℝ : ℝ) : ℂ) • atom g a := by
  ext x
  have h1 : HasFDerivAt (fun x => g (x - a.1)) (fderiv ℝ g (x - a.1)) x := by
    have := g.differentiableAt (x := x - a.1) |>.hasFDerivAt
    have t := HasFDerivAt.comp (g := g) (f := fun x => x - a.1) x this ((hasFDerivAt_id x).sub_const a.1)
    rwa [ContinuousLinearMap.comp_id] at t
  have h2 : HasFDerivAt (wave a.2) (wave a.2 x • dwave a.2) x := by
    have := ((contDiff_wave a.2).differentiable (by simp)).differentiableAt (x := x) |>.hasFDerivAt
    rwa [fderiv_wave] at this
  have h := (h1.fun_mul h2).fderiv
  change fderiv ℝ (fun x => g (x - a.1) * wave a.2 x) x v = fderiv ℝ g (x - a.1) v * wave a.2 x + _ * (g (x - a.1) * wave a.2 x)
  rw [h]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, dwave, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ofRealCLM_apply]
  ring

variable [FiniteDimensional ℝ V] {m : ℕ} {S : Submodule ℂ (𝓢(V, ℂ) →ₗ[ℂ] ℂ)}

theorem norm_le_coord (ξ : V) : ‖ξ‖ ≤ ∑ i, |⟪ξ, stdOrthonormalBasis ℝ V i⟫_ℝ| := by
  conv_lhs => rw [← (stdOrthonormalBasis ℝ V).sum_repr ξ]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, (stdOrthonormalBasis ℝ V).orthonormal.1 i, mul_one, Real.norm_eq_abs, OrthonormalBasis.repr_apply_apply, real_inner_comm]

/-- Rapid decay in the frequency. -/
theorem Tame.decay (h : Tame m S) (n : ℕ) : ∀ L ∈ S, ∀ g : 𝓢(V, ℂ),
    ∃ C, 0 ≤ C ∧ ∀ a, (1 + ‖a.2‖) ^ n * ‖L (atom g a)‖ ≤ C * wt a ^ m := by
  induction n with
  | zero =>
    intro L hL g
    obtain ⟨C, C0, hC⟩ := h.bound L hL
    obtain ⟨D, D0, hD⟩ := atom_bound g m
    refine ⟨C * D, mul_nonneg C0 D0, fun a => ?_⟩
    rw [pow_zero, one_mul, mul_assoc]
    exact (hC _).trans (mul_le_mul_of_nonneg_left (hD a) C0)
  | succ n ih =>
    intro L hL g
    let b := stdOrthonormalBasis ℝ V
    obtain ⟨C, C0, hC⟩ := ih L hL g
    choose D D0 hD using fun i => ih (L ∘ₗ dir (b i)) (h.deriv L hL (b i)) g
    choose E E0 hE using fun i => ih L hL (dir (b i) g)
    refine ⟨C + ∑ i, (D i + E i), add_nonneg C0 (Finset.sum_nonneg fun i _ => add_nonneg (D0 i) (E0 i)), fun a => ?_⟩
    set p := (1 + ‖a.2‖) ^ n with hp
    have p0 : 0 ≤ p := by positivity
    have key (i) : p * (|⟪a.2, b i⟫_ℝ| * ‖L (atom g a)‖) ≤ (D i + E i) * wt a ^ m := by
      have e : (2 * π * I * (⟪a.2, b i⟫_ℝ : ℝ) : ℂ) * L (atom g a) = (L ∘ₗ dir (b i)) (atom g a) - L (atom (dir (b i) g) a) := by
        rw [LinearMap.comp_apply, dir_atom, map_add, map_smul, smul_eq_mul]; ring
      have n1 : ‖(2 * π * I * (⟪a.2, b i⟫_ℝ : ℝ) : ℂ)‖ = 2 * π * |⟪a.2, b i⟫_ℝ| := by
        rw [norm_mul, norm_mul, norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]; simp
      have q := congrArg norm e
      rw [norm_mul, n1] at q
      have big : |⟪a.2, b i⟫_ℝ| * ‖L (atom g a)‖ ≤ 2 * π * |⟪a.2, b i⟫_ℝ| * ‖L (atom g a)‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        nlinarith [Real.pi_gt_three, abs_nonneg ⟪a.2, b i⟫_ℝ]
      calc _ ≤ p * (‖(L ∘ₗ dir (b i)) (atom g a)‖ + ‖L (atom (dir (b i) g) a)‖) :=
            mul_le_mul_of_nonneg_left (big.trans (q.trans_le (norm_sub_le _ _))) p0
        _ = p * ‖(L ∘ₗ dir (b i)) (atom g a)‖ + p * ‖L (atom (dir (b i) g) a)‖ := mul_add _ _ _
        _ ≤ D i * wt a ^ m + E i * wt a ^ m := add_le_add (hD i a) (hE i a)
        _ = _ := (add_mul _ _ _).symm
    calc (1 + ‖a.2‖) ^ (n + 1) * ‖L (atom g a)‖ = p * ‖L (atom g a)‖ + p * (‖a.2‖ * ‖L (atom g a)‖) := by rw [hp]; ring
      _ ≤ p * ‖L (atom g a)‖ + p * ((∑ i, |⟪a.2, b i⟫_ℝ|) * ‖L (atom g a)‖) := by
          gcongr; exact norm_le_coord a.2
      _ = p * ‖L (atom g a)‖ + ∑ i, p * (|⟪a.2, b i⟫_ℝ| * ‖L (atom g a)‖) := by rw [Finset.sum_mul, Finset.mul_sum]
      _ ≤ C * wt a ^ m + ∑ i, (D i + E i) * wt a ^ m := add_le_add (hC a) (Finset.sum_le_sum fun i _ => key i)
      _ = _ := by rw [← Finset.sum_mul, add_mul]

/-! ## Shrinking densities -/

variable [MeasurableSpace V] [BorelSpace V]

/-- Probability densities with supports that shrink to `p`. -/
def Shrinks (p : V) (f : ℕ → 𝓢(V, ℂ)) : Prop :=
  ∀ n, (∀ y, 0 ≤ (f n y).re ∧ (f n y).im = 0) ∧ ∫ y, f n y = 1 ∧ tsupport (f n) ⊆ closedBall p (1 / (n + 1))

theorem Shrinks.norm {p : V} {f : ℕ → 𝓢(V, ℂ)} (h : Shrinks p f) (n : ℕ) (y : V) : ‖f n y‖ = (f n y).re := by
  have e : f n y = ((f n y).re : ℂ) := Complex.ext rfl (by simp [((h n).1 y).2])
  rw [e, norm_real, Real.norm_of_nonneg ((h n).1 y).1, ofReal_re]

theorem Shrinks.mass {p : V} {f : ℕ → 𝓢(V, ℂ)} (h : Shrinks p f) (n : ℕ) : ∫ y, ‖f n y‖ = 1 := by
  simp only [h.norm]
  have := integral_re (𝕜 := ℂ) (f n).integrable (μ := volume)
  rw [(h n).2.1] at this
  simpa using this

/-- An average against a density is close to the value if the function is close to it on the support. -/
theorem Shrinks.near {p : V} {f : ℕ → 𝓢(V, ℂ)} (h : Shrinks p f) (n : ℕ) {F : V → ℂ} (hF : Continuous F) {c : ℂ} {ε : ℝ}
    (hc : ∀ y ∈ tsupport (f n), ‖F y - c‖ ≤ ε) : ‖(∫ y, f n y * F y) - c‖ ≤ ε := by
  have i1 := (f n).integrable (μ := volume)
  have cs : HasCompactSupport (f n) := (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (h n).2.2
  have i2 : Integrable fun y => f n y * F y := ((f n).continuous.mul hF).integrable_of_hasCompactSupport cs.mul_right
  have e : (∫ y, f n y * F y) - c = ∫ y, f n y * (F y - c) := by
    simp only [mul_sub]
    rw [integral_sub i2 (i1.mul_const c), integral_mul_const, (h n).2.1, one_mul]
  rw [e]
  refine (norm_integral_le_of_norm_le (i1.norm.mul_const ε) (Eventually.of_forall fun y => ?_)).trans_eq ?_
  · rw [norm_mul]
    by_cases hy : y ∈ tsupport (f n)
    · exact mul_le_mul_of_nonneg_left (hc y hy) (norm_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero, zero_mul, zero_mul]
  · rw [integral_mul_const, h.mass, one_mul]

theorem Shrinks.tendsto {p : V} {f : ℕ → 𝓢(V, ℂ)} (h : Shrinks p f) {F : V → ℂ} (hF : Continuous F) :
    Tendsto (fun n => ∫ y, f n y * F y) atTop (𝓝 (F p)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨r, r0, hr⟩ := Metric.continuousAt_iff.mp hF.continuousAt (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt r0
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  refine (h.near n hF fun y hy => ?_).trans_lt (half_lt_self hε)
  rw [← dist_eq_norm]
  refine (hr ((mem_closedBall.1 ((h n).2.2 hy)).trans_lt (lt_of_le_of_lt ?_ hN))).le
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)

/-- The transform at a shrinking density. -/
theorem Shrinks.amb_tendsto {p : V} {f : ℕ → 𝓢(V, ℂ)} (h : Shrinks p f) (g : 𝓢(V, ℂ)) (a : V × V) :
    Tendsto (fun n => amb g (f n) a) atTop (𝓝 (g (p - a.1) * wave (-a.2) p)) := by
  have c : Continuous fun x => g (x - a.1) * wave (-a.2) x :=
    (g.continuous.comp (continuous_id.sub continuous_const)).mul (contDiff_wave _).continuous
  simpa only [amb_eq, mul_assoc] using h.tendsto c

theorem Shrinks.amb_le {p : V} {f : ℕ → 𝓢(V, ℂ)} (h : Shrinks p f) (g : 𝓢(V, ℂ)) (n : ℕ) (a : V × V) : ‖amb g (f n) a‖ ≤ sn 0 g := by
  rw [amb_eq]
  refine (norm_integral_le_of_norm_le (((f n).integrable (μ := volume)).norm.mul_const (sn 0 g)) (Eventually.of_forall fun y => ?_)).trans_eq ?_
  · rw [norm_mul, norm_mul, norm_wave, mul_one]
    exact mul_le_mul_of_nonneg_left (norm_le_sn 0 g _) (norm_nonneg _)
  · rw [integral_mul_const, h.mass, one_mul]

/-- The transform vanishes when the window is far from the point. -/
theorem Shrinks.amb_far {p : V} {f : ℕ → 𝓢(V, ℂ)} (h : Shrinks p f) {g : 𝓢(V, ℂ)} {R : ℝ} (hg : tsupport g ⊆ closedBall 0 R) (n : ℕ) {a : V × V}
    (ha : ‖p‖ + R + 1 < ‖a.1‖) : amb g (f n) a = 0 := by
  rw [amb_eq, ← integral_zero V ℂ (μ := volume)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_contra h0
  have h1 := (h n).2.2 (subset_tsupport _ (left_ne_zero_of_mul (left_ne_zero_of_mul h0)))
  have h2 := hg (subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul h0)))
  rw [mem_closedBall, dist_eq_norm] at h1
  rw [mem_closedBall_zero_iff] at h2
  have h3 : (1 : ℝ) / (n + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
  have : ‖a.1‖ ≤ ‖x - p‖ + ‖x - a.1‖ + ‖p‖ := by
    calc ‖a.1‖ = ‖(x - p) - (x - a.1) + p‖ := by congr 1; abel
      _ ≤ ‖(x - p) - (x - a.1)‖ + ‖p‖ := norm_add_le _ _
      _ ≤ _ := by gcongr; exact norm_sub_le _ _
  linarith

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- An integrable bound for windows in a bounded region. -/
theorem region_bound {D K : ℝ} (D0 : 0 ≤ D) {F : V × V → ℂ} {k : ℕ} {a : V × V} (h : (1 + ‖a.2‖) ^ (m + k) * ‖F a‖ ≤ D * wt a ^ m)
    (ha : 1 + ‖a.1‖ ≤ K) : ‖F a‖ ≤ D * K ^ (m + k) * (wt a ^ k)⁻¹ := by
  have p1 : 0 < (1 + ‖a.1‖) := by positivity
  have p2 : 0 < (1 + ‖a.2‖) := by positivity
  have w : 0 < wt a ^ k := pow_pos (wt_pos a) k
  rw [← div_eq_mul_inv, le_div_iff₀ w]
  have h' : (1 + ‖a.2‖) ^ k * ‖F a‖ ≤ D * (1 + ‖a.1‖) ^ m := by
    refine le_of_mul_le_mul_left ?_ (pow_pos p2 m)
    calc _ = (1 + ‖a.2‖) ^ (m + k) * ‖F a‖ := by ring
      _ ≤ _ := h
      _ = _ := by rw [wt, mul_pow]; ring
  calc ‖F a‖ * wt a ^ k = (1 + ‖a.1‖) ^ k * ((1 + ‖a.2‖) ^ k * ‖F a‖) := by rw [wt, mul_pow]; ring
    _ ≤ (1 + ‖a.1‖) ^ k * (D * (1 + ‖a.1‖) ^ m) := by gcongr
    _ = D * (1 + ‖a.1‖) ^ (m + k) := by ring
    _ ≤ _ := by gcongr

/-- **The limit at a point.** -/
theorem Tame.exists_limit (h : Tame m S) {L : 𝓢(V, ℂ) →ₗ[ℂ] ℂ} (hL : L ∈ S) (p : V) :
    ∃ c, ∀ f, Shrinks p f → Tendsto (fun n => L (f n)) atTop (𝓝 c) := by
  obtain ⟨g, hg, h1⟩ := exists_window (V := V)
  obtain ⟨R', hR'⟩ := hg.isCompact.isBounded.subset_closedBall (0 : V)
  obtain ⟨R, R0, hR⟩ : ∃ R, 0 ≤ R ∧ tsupport g ⊆ closedBall 0 R := ⟨|R'|, abs_nonneg _, hR'.trans (closedBall_subset_closedBall (le_abs_self _))⟩
  obtain ⟨C, C0, hC⟩ := h.bound L hL
  obtain ⟨D, D0, hD⟩ := h.decay (m + dm V) L hL g
  let Λ := clmOf L C m C0 hC
  let K := 1 + (‖p‖ + R + 1)
  refine ⟨∫ a, g (p - a.1) * wave (-a.2) p * L (atom g a), fun f hf => ?_⟩
  have e (n : ℕ) : L (f n) = ∫ a, amb g (f n) a * L (atom g a) := (reproduce g hg (f n) h1 Λ).symm
  simp only [e]
  refine tendsto_integral_of_dominated_convergence (fun a => sn 0 g * (D * K ^ (m + dm V)) * (wt a ^ dm V)⁻¹) (fun n => ?_)
    (integrable_wt.const_mul _) (fun n => Eventually.of_forall fun a => ?_) (Eventually.of_forall fun a => (hf.amb_tendsto g a).mul_const _)
  · exact ((continuous_amb g (f n)).mul (Λ.continuous.comp (continuous_atom g hg))).aestronglyMeasurable
  · by_cases ha : ‖a.1‖ ≤ ‖p‖ + R + 1
    · have k : 1 + ‖a.1‖ ≤ K := add_le_add_right ha 1
      rw [norm_mul, mul_assoc]
      exact mul_le_mul (hf.amb_le g n a) (region_bound (F := fun a => L (atom g a)) D0 (hD a) k) (norm_nonneg _) (sn_nonneg _ _)
    · rw [hf.amb_far hR n (not_le.1 ha), zero_mul, norm_zero]
      have K0 : 0 ≤ K := by positivity
      have := sn_nonneg (V := V) 0 g
      have := wt_pos a
      positivity

end PointForm
