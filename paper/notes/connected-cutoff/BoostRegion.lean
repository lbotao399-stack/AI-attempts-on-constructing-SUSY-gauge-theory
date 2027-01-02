import BoostOrientation
import LorentzSmear

/-! # Simultaneous time bounds on the causal hull of a compact set -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Paper
open Matrix
noncomputable section
variable (A : SpecialLinearGroup (Fin 2) ℂ)

private theorem tilted_inverse (x : Space) :
    ((lorentzEquiv A).symm x).ofLp = lorentz A⁻¹ *ᵥ x.ofLp := by
  rw [← lorentz_inverse_apply A (((lorentzEquiv A).symm x).ofLp)]
  change lorentz A⁻¹ *ᵥ ((lorentzEquiv A) ((lorentzEquiv A).symm x)).ofLp = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

theorem tilted_time_entry (μ : Fin 4) :
    (lorentzEquiv A).symm (EuclideanSpace.single μ 1) 3 = lorentz A⁻¹ 3 μ := by
  rw [tilted_inverse]
  simp

private theorem causal_euclidean_bound (v : Space) (hv : 0 ≤ lorentzForm v v) :
    ‖v‖ ≤ 2 * |v 3| := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_abs,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_four]
  simp [lorentzForm,Fin.sum_univ_four,metric] at hv
  linarith only [hv,sq_nonneg (v 3)]

private theorem tilted_times {s t u v C D k : ℝ}
    (hu : |u| ≤ C) (hv : |v| ≤ D) (hk : 0 ≤ k)
    (hf : 0 < s → s ≤ k*t) (hp : s < 0 → k*t ≤ s) :
    |s| ≤ max (2+C) (k*(2+D)) ∨
      (2 < t+v ∧ 2 < s+u) ∨ (t+v < -2 ∧ s+u < -2) := by
  by_cases h : |s| ≤ max (2+C) (k*(2+D))
  · exact Or.inl h
  have h1 := (le_max_left _ _).trans_lt (lt_of_not_ge h)
  have h2 := (le_max_right _ _).trans_lt (lt_of_not_ge h)
  have hc := (abs_nonneg u).trans hu
  obtain ⟨hl,hr⟩ := abs_le.mp hu
  obtain ⟨hl',hr'⟩ := abs_le.mp hv
  rcases le_or_gt 0 s with hs|hs
  · rw [abs_of_nonneg hs] at h1 h2
    have h3 : 0 < s := by linarith only [hc,h1]
    have h4 := lt_of_mul_lt_mul_left (h2.trans_le (hf h3)) hk
    exact Or.inr (Or.inl ⟨by linarith only [h4,hl'],by linarith only [h1,hl]⟩)
  · rw [abs_of_neg hs] at h1 h2
    have h3 : k*(2+D) < k*(-t) := by
      rw [mul_neg]
      exact h2.trans_le (neg_le_neg (hp hs))
    have h4 := lt_of_mul_lt_mul_left h3 hk
    exact Or.inr (Or.inr ⟨by linarith only [h4,hr'],by linarith only [h1,hr]⟩)

/-- Outside one Euclidean ball, every point causally related to the
compact set is in the common far future or the common far past of the
two time coordinates. -/
theorem tilted_local_region (a : Space) {K : Set Space} (hK : IsCompact K) :
    ∃ M : ℝ, ∀ x ∈ {x : Space | ∃ u ∈ K, 0 ≤ lorentzForm (x-u) (x-u)},
      ‖x‖ < M ∨ (2 < (lorentzEquiv A).symm (x-a) 3 ∧ 2 < x 3) ∨
        ((lorentzEquiv A).symm (x-a) 3 < -2 ∧ x 3 < -2) := by
  let B := (lorentzEquiv A).symm
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (f:=id) continuousOn_id
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn (f:=fun u => B (u-a))
    (B.continuous.comp (continuous_id.sub continuous_const)).continuousOn
  let k := 2 * lorentz A 3 3
  let R := max (2+C) (k*(2+D))
  refine ⟨C + 2*(R+1),?_⟩
  rintro x ⟨u,hu,hv⟩
  have hx : |u 3| ≤ C := (PiLp.norm_apply_le u 3).trans (hC u hu)
  have hx' : |B (u-a) 3| ≤ D := (PiLp.norm_apply_le (B (u-a)) 3).trans (hD u hu)
  have hk : 0 ≤ k := mul_nonneg (by norm_num) (boost_time_nonneg A)
  have hf : 0 < (x-u) 3 → (x-u) 3 ≤ k * B (x-u) 3 := by
    intro ht
    unfold k B
    rw [tilted_inverse]
    simpa only [inv_inv] using boost_future A⁻¹ (x-u:Space).ofLp hv ht
  have hp : (x-u) 3 < 0 → k * B (x-u) 3 ≤ (x-u) 3 := by
    intro ht
    unfold k B
    rw [tilted_inverse]
    simpa only [inv_inv] using boost_past A⁻¹ (x-u:Space).ofLp hv ht
  rcases tilted_times hx hx' hk hf hp with ht|ht
  · left
    have he : ‖x‖ ≤ ‖x-u‖ + ‖u‖ := by simpa only [sub_add_cancel] using norm_add_le (x-u) u
    have hb : ‖x-u‖ ≤ 2*R :=
      (causal_euclidean_bound (x-u) hv).trans (mul_le_mul_of_nonneg_left ht (by norm_num))
    have hu' : ‖u‖ ≤ C := hC u hu
    linarith only [he,hb,hu']
  right
  have hu' : (x-u) 3 + u 3 = x 3 := by simp
  have hv' : B (x-u) 3 + B (u-a) 3 = B (x-a) 3 := by
    change (B (x-u)+B (u-a)) 3 = _
    rw [← map_add,sub_add_sub_cancel]
  rw [hu',hv'] at ht
  exact ht

end
end Paper
