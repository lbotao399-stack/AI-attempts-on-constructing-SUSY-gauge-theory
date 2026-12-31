import ChargeLimit.HeatFlow
import ChargeLimit.HeatPointLimit

/-! One nonnegative smooth approximate identity in the three spatial
directions. Its j-jet is bounded by a fixed constant times r^(-3-j). -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat

open Complex Metric SchwartzKernel
abbrev Profile := 𝓢(Three,ℂ)

def seed : ContDiffBump (0:Three) := ⟨1/2,1,by norm_num,by norm_num⟩

def unitProfile : Profile :=
  ((seed.hasCompactSupport_normed (μ:=volume)).comp_left
    (g:=Complex.ofReal) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (seed.contDiff_normed (μ:=volume)))

lemma unitProfile_apply (x : Three) : unitProfile x = (seed.normed volume x : ℂ) := rfl

variable {r : ℝ}
private def rescale (hr : r ≠ 0) : Three ≃L[ℝ] Three where
  toFun x := r⁻¹ • x
  invFun x := r • x
  left_inv := smul_inv_smul₀ hr
  right_inv := inv_smul_smul₀ hr
  map_add' := smul_add _
  map_smul' s x := smul_comm _ s x
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def mollifier (r : ℝ) : Profile :=
  if h : r ≠ 0 then ((r⁻¹ : ℝ) : ℂ)^3 •
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (rescale h) unitProfile)
  else 0

lemma mollifier_apply (hr : 0 < r) (x : Three) :
    mollifier r x = ((r⁻¹ : ℝ) : ℂ)^3 * unitProfile (r⁻¹ • x) := by
  rw [mollifier,dif_pos hr.ne']
  rfl

lemma mollifier_support (hr : 0 < r) : tsupport (mollifier r) ⊆ closedBall 0 r := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  rw [Function.mem_support,mollifier_apply hr,unitProfile_apply] at hx
  have hm : r⁻¹ • x ∈ Function.support (seed.normed volume) :=
    ofReal_ne_zero.mp (right_ne_zero_of_mul hx)
  rw [ContDiffBump.support_normed_eq,mem_ball_zero_iff,norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hr.le),inv_mul_lt_iff₀ hr] at hm
  rw [mem_closedBall_zero_iff]
  exact hm.le.trans_eq (mul_one r)

lemma mollifier_mass (hr : 0 < r) : (∫ x, mollifier r x) = 1 := by
  have he := Measure.integral_comp_inv_smul_of_nonneg volume (⇑unitProfile) hr.le
  rw [show Module.finrank ℝ Three = 3 by simp [Three],real_smul,ofReal_pow] at he
  have hi : (∫ x, unitProfile x) = 1 := by
    simp only [unitProfile_apply,integral_complex_ofReal,ContDiffBump.integral_normed,ofReal_one]
  simp_rw [mollifier_apply hr]
  rw [integral_const_mul,he,hi,mul_one,ofReal_inv,inv_pow,inv_mul_cancel₀]
  exact pow_ne_zero _ (ofReal_ne_zero.mpr hr.ne')

lemma mollifier_norm (hr : 0 < r) : (∫ x, ‖mollifier r x‖) = 1 := by
  have he (x : Three) : (‖mollifier r x‖ : ℂ) = mollifier r x := by
    rw [mollifier_apply hr,unitProfile_apply,norm_mul,norm_pow,
      norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),norm_real,
      Real.norm_of_nonneg (seed.nonneg_normed _),ofReal_mul,ofReal_pow]
  apply ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [he,mollifier_mass hr,ofReal_one]

lemma mollifier_derivative (hr : Scale r) {n j : ℕ} (hn : n ≤ j) (x : Three) :
    ‖iteratedFDeriv ℝ n (mollifier r) x‖ ≤ sn j unitProfile * r⁻¹ ^ (3+j) := by
  let L := r⁻¹ • ContinuousLinearMap.id ℝ Three
  have hl : ‖L‖ ≤ r⁻¹ := by
    rw [show L = _ from rfl,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.1.le)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hr.1.le) ContinuousLinearMap.norm_id_le
  have he : ⇑(mollifier r) = fun y => ((r⁻¹:ℝ):ℂ)^3 • (⇑unitProfile ∘ L) y :=
    funext (mollifier_apply hr.1)
  rw [he,iteratedFDeriv_const_smul_apply' ((unitProfile.smooth n).comp L.contDiff).contDiffAt,
    norm_smul,norm_pow,norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hr.1.le),
    L.iteratedFDeriv_comp_right (unitProfile.smooth ⊤) x (by exact_mod_cast le_top)]
  have hi := (one_le_inv₀ hr.1).mpr hr.2
  rw [pow_add,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_)
    (by have := hr.1; positivity)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact mul_le_mul (norm_iteratedFDeriv_le_sn hn _ _)
    ((pow_le_pow_left₀ (norm_nonneg L) hl n).trans (pow_le_pow_right₀ hi hn))
    (by positivity) (sn_nonneg _ _)

end ChargeLimit.Heat
