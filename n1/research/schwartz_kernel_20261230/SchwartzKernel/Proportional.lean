import SchwartzKernel.Translate
import SchwartzKernel.Compact

/-! # Near a point a functional that vanishes on derivatives is a constant times the integral

For `f` and `h` with small supports the convolution of the two is an integral of translates of `f`, and also of `h`. The functional has the same
value on all translates. So `ℓ f ∫ h = ℓ h ∫ f`. -/

noncomputable section

open scoped ContDiff SchwartzMap Topology Convolution
open MeasureTheory Filter Metric

namespace SchwartzKernel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The convolution, centered at `p`. -/
theorem exists_conv {p : V} {r : ℝ} {f h : 𝓢(V, ℂ)} (hf : tsupport f ⊆ closedBall p r) (hh : tsupport h ⊆ closedBall p r) :
    ∃ k : 𝓢(V, ℂ), (∀ x, k x = ∫ t, h (p + t) * f (x - t)) ∧ tsupport k ⊆ closedBall p (r + r) := by
  have cf := compact_of_ball hf
  have ch := compact_of_ball hh
  have c1 : Continuous fun t => h (p + t) := h.continuous.comp (continuous_const.add continuous_id)
  have s1 : HasCompactSupport fun t => h (p + t) := ch.comp_homeomorph (Homeomorph.addLeft p)
  have sm : ContDiff ℝ ∞ ((fun t => h (p + t)) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] f) :=
    cf.contDiff_convolution_right _ (c1.locallyIntegrable) (f.smooth ⊤)
  have sc : HasCompactSupport ((fun t => h (p + t)) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] f) := s1.convolution _ cf
  refine ⟨ofCompact _ sm sc, fun x => rfl, closure_minimal (fun x hx => ?_) isClosed_closedBall⟩
  by_contra hn
  refine hx ?_
  change ∫ t, h (p + t) * f (x - t) = 0
  rw [← integral_zero V ℂ (μ := volume)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  by_contra h0
  have h1 := hh (subset_tsupport _ (left_ne_zero_of_mul h0))
  have h2 := hf (subset_tsupport _ (right_ne_zero_of_mul h0))
  rw [mem_closedBall, dist_eq_norm] at h1 h2 hn
  rw [add_sub_cancel_left] at h1
  refine hn ?_
  calc ‖x - p‖ = ‖(x - t - p) + t‖ := by congr 1; abel
    _ ≤ ‖x - t - p‖ + ‖t‖ := norm_add_le _ _
    _ ≤ r + r := add_le_add h2 h1

variable {ℓ : 𝓢(V, ℂ) → ℂ}

theorem Loc.conv {p : V} {r : ℝ} (h : Loc (closedBall p (r + r)) ℓ)
    (hd : ∀ v (f : 𝓢(V, ℂ)), tsupport f ⊆ closedBall p (r + r) → ℓ (SchwartzMap.pderivCLM ℂ v f) = 0) {f g : 𝓢(V, ℂ)}
    (hf : tsupport f ⊆ closedBall p r) (hg : tsupport g ⊆ closedBall p r) (k : 𝓢(V, ℂ)) (hk : ∀ x, k x = ∫ t, g (p + t) * f (x - t))
    (ks : tsupport k ⊆ closedBall p (r + r)) : ℓ k = ℓ f * ∫ x, g x := by
  have cf := compact_of_ball hf
  have c1 : Continuous fun t => g (p + t) := g.continuous.comp (continuous_const.add continuous_id)
  have s1 : HasCompactSupport fun t => g (p + t) := (compact_of_ball hg).comp_homeomorph (Homeomorph.addLeft p)
  have small {t : V} (ht : g (p + t) ≠ 0) : ‖t‖ ≤ r := by
    have := hg (subset_tsupport _ ht)
    rwa [mem_closedBall, dist_eq_norm, add_sub_cancel_left] at this
  have hf' (ht : 0 ≤ r) : tsupport f ⊆ closedBall p (r + r) := hf.trans (closedBall_subset_closedBall (by linarith))
  have hG : Continuous fun t => g (p + t) • tr f t := c1.smul (continuous_tr f cf)
  have hs (t : V) : tsupport (g (p + t) • tr f t : 𝓢(V, ℂ)) ⊆ closedBall p (r + r) := by
    by_cases ht : g (p + t) = 0
    · rw [ht, zero_smul]; exact tsupport_zero_sub _
    · exact (suppIn _ isClosed_closedBall).smul_mem _ (x := tr f t) (tsupport_tr hf (small ht))
  have int (m : ℕ) : Integrable fun t => sn m (g (p + t) • tr f t) := by
    refine Continuous.integrable_of_hasCompactSupport ((continuous_sn m).comp hG) (s1.mono fun t ht => ?_)
    intro h0
    refine ht ?_
    change sn m (g (p + t) • tr f t) = 0
    rw [show g (p + t) = 0 from h0, zero_smul, map_zero]
  have key := h.integral isClosed_closedBall _ hG hs k ks (fun x => by
    rw [hk]; exact integral_congr_ae (Eventually.of_forall fun t => by simp only [SchwartzMap.smul_apply, tr_apply, smul_eq_mul])) int
  rw [← key, ← integral_add_left_eq_self (fun x => g x) p, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  change ℓ (g (p + t) • tr f t) = ℓ f * g (p + t)
  by_cases ht : g (p + t) = 0
  · rw [ht, zero_smul, h.zero, mul_zero]
  · have l := h.lin (g (p + t)) (tr f t) 0 (tsupport_tr hf (small ht)) (tsupport_zero_sub _)
    rw [add_zero, h.zero, add_zero, h.shift hd hf (small ht)] at l
    rw [l, mul_comm]

/-- **Near a point the functional is a constant times the integral.** -/
theorem Loc.proportional {p : V} {r : ℝ} (h : Loc (closedBall p (r + r)) ℓ)
    (hd : ∀ v (f : 𝓢(V, ℂ)), tsupport f ⊆ closedBall p (r + r) → ℓ (SchwartzMap.pderivCLM ℂ v f) = 0) {f g : 𝓢(V, ℂ)}
    (hf : tsupport f ⊆ closedBall p r) (hg : tsupport g ⊆ closedBall p r) : ℓ f * ∫ x, g x = ℓ g * ∫ x, f x := by
  obtain ⟨k, hk, ks⟩ := exists_conv hf hg
  rw [← h.conv hd hf hg k hk ks]
  refine h.conv hd hg hf k (fun x => ?_) ks
  rw [hk, ← integral_sub_left_eq_self (fun t => g (p + t) * f (x - t)) volume (x - p)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have e1 : p + (x - p - t) = x - t := by abel
  have e2 : x - (x - p - t) = p + t := by abel
  simp only [e1, e2, mul_comm]

/-- A function with support in a given ball and integral one. -/
theorem exists_bump (p : V) {r : ℝ} (hr : 0 < r) : ∃ h : 𝓢(V, ℂ), tsupport h ⊆ closedBall p r ∧ ∫ x, h x = 1 := by
  let φ : ContDiffBump p := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have I := φ.integral_pos (μ := volume)
  set c := ∫ x, φ x with hc
  have hs : ContDiff ℝ ∞ fun x => ((c⁻¹ * φ x : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp (contDiff_const.mul φ.contDiff)
  have hz : HasCompactSupport fun x => ((c⁻¹ * φ x : ℝ) : ℂ) :=
    (φ.hasCompactSupport.mul_left (f := fun _ => c⁻¹)).comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero
  refine ⟨ofCompact _ hs hz, closure_minimal (fun x hx => ?_) isClosed_closedBall, ?_⟩
  · by_contra h
    have : φ x = 0 := φ.zero_of_le_dist (by rw [mem_closedBall, not_le] at h; exact h.le)
    exact hx (by change ((c⁻¹ * φ x : ℝ) : ℂ) = 0; rw [this, mul_zero, Complex.ofReal_zero])
  · change ∫ x, ((c⁻¹ * φ x : ℝ) : ℂ) = 1
    rw [integral_complex_ofReal, integral_const_mul, ← hc, inv_mul_cancel₀ I.ne', Complex.ofReal_one]

end SchwartzKernel
