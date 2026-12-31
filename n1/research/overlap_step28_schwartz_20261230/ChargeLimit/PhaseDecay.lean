import ChargeLimit.HeatBoundary

/-! Exponential decay in every Schwartz seminorm on a compact set
separated from a frequency half-space. The constants may depend on
the support and the seminorm, but the test is fixed as s grows. -/
noncomputable section
open Paper Complex Filter MeasureTheory Set FourierTransform
open scoped Topology SchwartzMap FourierTransform InnerProductSpace
namespace ChargeLimit.Heat
open Ordered Tubes
variable {k : ℕ} {H : ComplexPoints k → ℂ} {N : ℕ} {C : ℝ} {z : ComplexPoints k}
  {F : Functional k} {φ : 𝓢(Bundle k,ℂ)}

open SchwartzKernel

lemma decay_margin (hφ : HasCompactSupport (⇑φ))
    (hz : ∀ ξ ∈ tsupport φ, 0 < (exponent k z ξ).re) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ξ ∈ tsupport φ, δ ≤ (exponent k z ξ).re := by
  by_cases hn : (tsupport φ).Nonempty
  · obtain ⟨x,hx,hm⟩ := hφ.isCompact.exists_isMinOn hn
      ((Complex.continuous_re.comp (exponent k z).continuous).continuousOn)
    exact ⟨_,hz x hx,fun _ hy => hm hy⟩
  exact ⟨1,one_pos,fun x hx => (hn ⟨x,hx⟩).elim⟩

lemma decay_jet (hφ : HasCompactSupport (⇑φ)) {δ s : ℝ} (hs : 1 ≤ s)
    (hd : ∀ ξ ∈ tsupport φ, δ ≤ (exponent k z ξ).re)
    (n : ℕ) {x : Bundle k} (hx : x ∈ tsupport φ) :
    ‖iteratedFDeriv ℝ n (phase hφ (-((s:ℂ) • z))) x‖ ≤
      2^n * sn n φ * (s*(1+‖exponent k z‖))^n * Real.exp (-δ*s) := by
  have hb : JetBound φ n 0 (sn n φ) := fun j hj y => by
    rw [pow_zero,mul_one]
    exact norm_iteratedFDeriv_le_sn hj φ y
  have hs' := zero_le_one.trans hs
  have hr : 1 ≤ s*(1+‖exponent k z‖) :=
    one_le_mul_of_one_le_of_one_le hs (le_add_of_nonneg_right (norm_nonneg _))
  have hl : ‖exponent k (-((s:ℂ) • z))‖ ≤ s*(1+‖exponent k z‖) := by
    rw [map_neg,norm_neg,map_smul,norm_smul,norm_real,Real.norm_of_nonneg hs']
    gcongr
    exact le_add_of_nonneg_left zero_le_one
  refine (exponential_product φ (φ.smooth ⊤) hb x _ hr hl).trans ?_
  rw [pow_zero,mul_one]
  have hc := sn_nonneg n φ
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [map_neg,map_smul,neg_apply,smul_apply,smul_eq_mul,neg_re,Complex.mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,neg_mul,mul_comm δ]
  exact neg_le_neg (mul_le_mul_of_nonneg_left (hd x hx) hs')

theorem phase_decay (hφ : HasCompactSupport (⇑φ))
    (hz : ∀ ξ ∈ tsupport φ, 0 < (exponent k z ξ).re) :
    Tendsto (fun s : ℝ => phase hφ (-((s:ℂ) • z))) atTop (𝓝 0) := by
  obtain ⟨δ,hδ,hd⟩ := decay_margin hφ hz
  obtain ⟨R,hR⟩ := hφ.isCompact.exists_bound_of_continuousOn (f:=id) continuousOn_id
  refine ((schwartz_withSeminorms ℂ (Bundle k) ℂ).tendsto_nhds _ _).mpr
    fun ⟨p,n⟩ ε hε => ?_
  let B := R^p * (2^n * sn n φ * (1+‖exponent k z‖)^n)
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n:ℝ) δ hδ).const_mul B
  simp only [Real.rpow_natCast,mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds (half_pos hε)),eventually_ge_atTop 1] with s he hs
  rw [sub_zero]
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℂ p n _ (half_pos hε).le fun x => ?_)
    (half_lt_self hε)
  by_cases hx : x ∈ tsupport φ
  · refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg x) (hR x hx) p)
      (decay_jet hφ hs hd n hx) (norm_nonneg _) (pow_nonneg ((norm_nonneg x).trans (hR x hx)) p)).trans ?_
    refine le_trans (le_of_eq ?_) he
    unfold B
    rw [mul_pow]
    ring
  rw [jet_zero_off (fun hy => hx (phase_support hφ _ hy)),norm_zero,mul_zero]
  exact (half_pos hε).le

end ChargeLimit.Heat
