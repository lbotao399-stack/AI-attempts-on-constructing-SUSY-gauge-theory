import SchwartzKernel.Amb
import SchwartzKernel.Integral

/-! # The reproducing formula

If `g` has compact support and `∫ g² = 1`, then `L f = ∫ amb g f a • L (atom g a) da` for each continuous linear map `L` into a Banach
space, and the atoms are total in the Schwartz space. -/

noncomputable section

open scoped ContDiff SchwartzMap Topology FourierTransform InnerProductSpace Real

open MeasureTheory Filter Complex Module

namespace SchwartzKernel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- An exponent for which the inverse weight is integrable. -/
def dm (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : ℕ := finrank ℝ V + 1

theorem integrable_wt : Integrable fun a : V × V => (wt a ^ dm V)⁻¹ := by
  have h : Integrable fun x : V => ((1 + ‖x‖) ^ dm V)⁻¹ := by
    have := integrable_one_add_norm (E := V) (μ := volume) (r := (dm V : ℝ)) (by unfold dm; push_cast; linarith)
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  refine (h.mul_prod h).congr (Eventually.of_forall fun a => ?_)
  simp only [wt, mul_pow, mul_inv]

theorem amb_decay (g : 𝓢(V, ℂ)) (m : ℕ) :
    ∃ C n, 0 ≤ C ∧ ∀ f a, wt a ^ m * ‖amb g f a‖ ≤ C * sn n f * (wt a ^ dm V)⁻¹ := by
  obtain ⟨C, n, h0, h⟩ := amb_bound g (m + dm V)
  refine ⟨C, n, h0, fun f a => ?_⟩
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (wt_pos a) _)]
  calc _ = wt a ^ (m + dm V) * ‖amb g f a‖ := by rw [pow_add]; ring
    _ ≤ _ := h f a

theorem norm_atom_le (g : 𝓢(V, ℂ)) (a : V × V) (x : V) : ‖atom g a x‖ ≤ sn 0 g := by
  rw [atom_apply, norm_mul, norm_wave, mul_one]; exact norm_le_sn 0 g _

theorem integrable_amb_atom (g f : 𝓢(V, ℂ)) (x : V) : Integrable fun a => amb g f a * atom g a x := by
  obtain ⟨C, n, h0, h⟩ := amb_decay g 0
  refine ((integrable_wt (V := V)).const_mul (C * sn n f * sn 0 g)).mono' ?_ (Eventually.of_forall fun a => ?_)
  · have : Continuous fun a : V × V => atom g a x :=
      (contDiff_atom_uncurried g).continuous.comp (continuous_id.prodMk continuous_const)
    exact ((continuous_amb g f).mul this).aestronglyMeasurable
  · have := h f a
    rw [pow_zero, one_mul] at this
    rw [norm_mul]
    calc _ ≤ C * sn n f * (wt a ^ dm V)⁻¹ * sn 0 g := mul_le_mul this (norm_atom_le g a x) (norm_nonneg _) ((norm_nonneg _).trans this)
      _ = _ := by ring

theorem reconstruct (g : 𝓢(V, ℂ)) (h1 : ∫ x, g x * g x = 1) (f : 𝓢(V, ℂ)) (x : V) : f x = ∫ a, amb g f a * atom g a x := by
  rw [Measure.volume_eq_prod, integral_prod _ (integrable_amb_atom g f x)]
  have inner (y : V) : ∫ ξ, amb g f (y, ξ) * atom g (y, ξ) x = f x * (g (x - y) * g (x - y)) := by
    have inv : 𝓕⁻ (𝓕 (cut g y f : V → ℂ)) x = cut g y f x :=
      congrFun ((cut g y f).continuous.fourierInv_fourier_eq (cut g y f).integrable
        (FourierTransform.fourierCLM ℂ 𝓢(V, ℂ) (cut g y f)).integrable) x
    rw [Real.fourierInv_eq'] at inv
    calc _ = ∫ ξ, g (x - y) * (cexp (((2 * π * ⟪ξ, x⟫_ℝ : ℝ) : ℂ) * I) • 𝓕 (cut g y f : V → ℂ) ξ) := by
          refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
          simp only [amb, SchwartzMap.fourier_coe, atom_apply, wave, smul_eq_mul, real_inner_comm]; ring
      _ = _ := by rw [integral_const_mul, inv, cut_apply]; ring
  simp_rw [inner]
  rw [integral_const_mul, integral_sub_left_eq_self (fun z => g z * g z) volume x, h1, mul_one]

section Main

variable (g : 𝓢(V, ℂ)) (hg : HasCompactSupport g) (f : 𝓢(V, ℂ))

include hg in
theorem continuous_amb_atom : Continuous fun a => amb g f a • atom g a := (continuous_amb g f).smul (continuous_atom g hg)

include hg in
theorem integrable_sn (m : ℕ) : Integrable fun a => sn m (amb g f a • atom g a) := by
  obtain ⟨C, h0, h⟩ := atom_bound g m
  obtain ⟨C', n, h0', h'⟩ := amb_decay g m
  refine ((integrable_wt (V := V)).const_mul (C * (C' * sn n f))).mono'
    ((continuous_sn m).comp (continuous_amb_atom g hg f)).aestronglyMeasurable (Eventually.of_forall fun a => ?_)
  rw [Real.norm_of_nonneg (sn_nonneg _ _), map_smul_eq_mul]
  calc _ ≤ ‖amb g f a‖ * (C * wt a ^ m) := mul_le_mul_of_nonneg_left (h a) (norm_nonneg _)
    _ = C * (wt a ^ m * ‖amb g f a‖) := by ring
    _ ≤ C * (C' * sn n f * (wt a ^ dm V)⁻¹) := mul_le_mul_of_nonneg_left (h' f a) h0
    _ = _ := by ring

include hg in
/-- **The reproducing formula** for a continuous linear map. -/
theorem reproduce (h1 : ∫ x, g x * g x = 1) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (L : 𝓢(V, ℂ) →L[ℂ] F) : ∫ a, amb g f a • L (atom g a) = L f := by
  simp_rw [← map_smul]
  exact integral_clm _ (continuous_amb_atom g hg f) f (reconstruct g h1 f) (integrable_sn g hg f) L

include hg in
/-- **The atoms are total.** -/
theorem atoms_dense (h1 : ∫ x, g x * g x = 1) : Dense (Submodule.span ℂ (Set.range (atom g)) : Set 𝓢(V, ℂ)) := by
  intro f
  rw [mem_closure_iff_nhds_basis (schwartz_withSeminorms ℂ V ℂ).hasBasis_ball]
  rintro ⟨s, r⟩ hr
  obtain ⟨m, hm⟩ := sup_le_sn (V := V) s
  set T := (Submodule.span ℂ (Set.range (atom g))).map (J m : 𝓢(V, ℂ) →L[ℂ] Jets V m).toLinearMap with hT
  have mem : J m f ∈ T.topologicalClosure := by
    rw [← integral_jet _ (continuous_amb_atom g hg f) f (reconstruct g h1 f) (integrable_sn g hg f) m]
    refine integral_mem_closed _ (Submodule.isClosed_topologicalClosure _) _
      (integrable_clm _ (continuous_amb_atom g hg f) (integrable_sn g hg f) (J m)) fun a => T.le_topologicalClosure ?_
    exact Submodule.mem_map_of_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩))
  obtain ⟨_, ⟨P, hP, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp mem r hr
  refine ⟨P, hP, ?_⟩
  rw [Seminorm.mem_ball]
  refine ((hm _).trans (sn_le_norm_jet m _)).trans_lt ?_
  rw [← J_apply, map_sub, ← dist_eq_norm, dist_comm]
  exact hd

end Main

end SchwartzKernel
