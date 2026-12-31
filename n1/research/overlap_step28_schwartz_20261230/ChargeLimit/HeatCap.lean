import ChargeLimit.HeatContinuation

/-! A scalar smooth cutoff of the growing half of the exponential.
Composition with moving real-linear forms is continuous on Schwartz
tests, including when the form tends to zero from arbitrary directions. -/
noncomputable section
open Paper Complex Filter MeasureTheory Set FourierTransform
open scoped Topology SchwartzMap FourierTransform InnerProductSpace
namespace ChargeLimit.Heat
open Ordered Tubes
variable {k : ℕ} {H : ComplexPoints k → ℂ} {N : ℕ} {C : ℝ} {z : ComplexPoints k}
  {F : Functional k} {φ : 𝓢(Bundle k,ℂ)}

open scoped ContDiff

def gate (a : ℂ) := (Real.smoothTransition (2 - a.re) : ℂ)

lemma gate_growth : Function.HasTemperateGrowth gate :=
  ofRealCLM.hasTemperateGrowth.comp (transition_growth.comp
    ((Function.HasTemperateGrowth.const 2).sub reCLM.hasTemperateGrowth))

lemma gate_damped : Damped gate (ContinuousLinearMap.id ℝ ℂ) 2 0 := by
  intro x hx
  have h : x ∈ {a : ℂ | a.re ≤ 2} := by
    refine closure_minimal ?_ (isClosed_le continuous_re continuous_const) hx
    intro a ha
    change a.re ≤ 2
    by_contra! hn
    exact ha (by rw [gate,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hn.le),ofReal_zero])
  rw [zero_mul,sub_zero]
  exact h

def capped (a : ℂ) := gate a * exp a

lemma capped_growth : Function.HasTemperateGrowth capped := by
  have he : capped = edgeFactor gate (ContinuousLinearMap.id ℝ ℂ) 1 := by
    funext a
    rw [edgeFactor,one_smul]
    rfl
  rw [he]
  exact edge_growth gate_growth gate_damped le_rfl zero_le_one

lemma cap_agrees {a : ℂ} (ha : a.re ≤ 1) : capped a = exp a := by
  rw [capped,gate,Real.smoothTransition.one_of_one_le (by linarith),ofReal_one,one_mul]

lemma caps_jet (g : ℂ → ℂ) (hg : Function.HasTemperateGrowth g)
    (L : Bundle k →L[ℝ] ℂ) (n : ℕ) :
    ∃ p C, 0 ≤ C ∧ ∀ᶠ M : Bundle k →L[ℝ] ℂ in 𝓝 L, JetBound (g ∘ M) n p C := by
  obtain ⟨p,C,hC,h⟩ := hg.norm_iteratedFDeriv_le_uniform n
  let R := 1+‖L‖
  have hR : 1 ≤ R := le_add_of_nonneg_right (norm_nonneg _)
  have hp : 0 < R := one_pos.trans_le hR
  refine ⟨p,C * R^p * R^n,by positivity,?_⟩
  filter_upwards [continuous_norm.continuousAt (x:=L) |>.eventually
    (gt_mem_nhds (show ‖L‖ < R from lt_add_of_pos_left _ one_pos))] with M hM j hj x
  rw [M.iteratedFDeriv_comp_right hg.1 x (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hm : 1+‖M x‖ ≤ R*(1+‖x‖) := by
    rw [mul_add,mul_one]
    exact add_le_add hR ((M.le_opNorm x).trans (mul_le_mul_of_nonneg_right hM.le (norm_nonneg _)))
  refine (mul_le_mul (h j hj (M x)) ((pow_le_pow_left₀ (norm_nonneg M) hM.le j).trans
    (pow_le_pow_right₀ hR hj)) (by positivity) (by positivity)).trans ?_
  calc
    _ ≤ C * (R*(1+‖x‖))^p * R^n := by gcongr
    _ = _ := by rw [mul_pow]; ring

def damp (z : ComplexPoints k) : 𝓢(Bundle k,ℂ) →L[ℂ] 𝓢(Bundle k,ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (capped ∘ exponent k z)

lemma damp_apply (z : ComplexPoints k) (φ : 𝓢(Bundle k,ℂ)) (ξ : Bundle k) :
    damp z φ ξ = capped (exponent k z ξ) * φ ξ :=
  SchwartzMap.smulLeftCLM_apply_apply
    (capped_growth.comp (exponent k z).hasTemperateGrowth) φ ξ

lemma damp_zero (φ : 𝓢(Bundle k,ℂ)) : damp 0 φ = φ := by
  ext x
  simp [damp_apply,cap_agrees]

theorem continuous_damp (φ : 𝓢(Bundle k,ℂ)) : Continuous fun z => damp z φ := by
  let Γ (y : (Bundle k →L[ℝ] ℂ) × Bundle k) := capped (y.1 y.2)
  have hs : ContDiff ℝ ∞ Γ := capped_growth.1.comp (contDiff_fst.clm_apply contDiff_snd)
  refine continuous_multiplied φ _ (exponent k) (exponent k).continuous Γ hs
    (fun z => damp_apply z φ) ?_
  intro z n
  obtain ⟨p,C,hC,hh⟩ := caps_jet capped capped_growth (exponent k z) n
  exact ⟨p,C,hC,((exponent k).continuous.tendsto z).eventually hh⟩

end ChargeLimit.Heat
