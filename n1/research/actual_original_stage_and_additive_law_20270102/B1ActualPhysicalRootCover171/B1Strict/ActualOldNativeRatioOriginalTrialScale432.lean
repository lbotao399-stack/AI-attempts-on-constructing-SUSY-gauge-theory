import ActualPaperOriginalTrialDiskDensity432
/-! Original actual narrow disk also gives a fixed comparison-scale
cap if the original y is its real x reference. No independent y
selection; both equalities are explicit. -/
namespace Step17Source.Occupied.Marked
open Paper
noncomputable section
theorem actualOldNativeRatioOriginalTrialScale432(β:ℂ)(x c ell:ℝ)(hx:0<x)(hell:0<ell)
    (hdel:12≤ell^30)(hc:3*x/4≤c)(hc':c≤3*x/2)(hdisk:‖β-(c:ℂ)‖≤3*x/ell^30):
    0<β.re ∧ x/β.re≤2 ∧ ‖β‖≤2*x:=by
  have hpow:0<ell^30:=pow_pos hell _
  have hd:3*x/ell^30≤x/4:=by
    apply (div_le_iff₀ hpow).2
    nlinarith [mul_le_mul_of_nonneg_left hdel hx.le]
  have hre:|β.re-c|≤3*x/ell^30:=by
    simpa using (Complex.abs_re_le_norm (β-(c:ℂ))).trans hdisk
  have hr:x/2≤β.re:=by linarith [(abs_le.mp hre).1]
  have hrp:0<β.re:=by linarith
  refine ⟨hrp,(div_le_iff₀ hrp).2 (by linarith),?_⟩
  have hcp:0≤c:=by linarith
  calc
    _=‖(β-(c:ℂ))+(c:ℂ)‖:=by congr 1;ring
    _≤‖β-(c:ℂ)‖+‖(c:ℂ)‖:=norm_add_le _ _
    _≤2*x:=by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hcp];linarith
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioOriginalTrialScale432
