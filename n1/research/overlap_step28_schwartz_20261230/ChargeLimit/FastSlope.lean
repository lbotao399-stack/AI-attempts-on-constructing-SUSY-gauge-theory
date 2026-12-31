import ChargeLimit.FastBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-! The integral of a directional derivative is zero. Thus one more
derivative of control on the error buys a factor of the mesh. -/
noncomputable section
open Paper Filter Set MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.Cubes
open Ordered
variable {N : ℕ+} {a : ℝ} {k : ℕ}

variable {d j m : ℕ} {K R : ℝ} {f : 𝓢(Points k,ℂ)} {u : Points k}

open scoped ContDiff

def slope (f : 𝓢(Points k,ℂ)) (v : Points k) : 𝓢(Points k,ℂ) :=
  SchwartzMap.evalCLM ℂ _ ℂ v (SchwartzMap.fderivCLM ℂ _ ℂ f)

lemma slope_apply (f : 𝓢(Points k,ℂ)) (v x : Points k) :
    slope f v x = fderiv ℝ f x v := rfl

lemma slope_integral (f : 𝓢(Points k,ℂ)) (v : Points k) :
    (∫ x, slope f v x) = 0 := by
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (μ:=volume) (f:=fun _ => (1:ℝ)) (g:=⇑f) (v:=v)
    (by simp) (by simpa only [one_smul] using! integrable (slope f v))
    (by simpa only [one_smul] using integrable f)
    (fun _ _ => differentiableAt_const _) (fun _ _ => f.differentiableAt)
  simpa [slope_apply] using h

lemma slope_estimate (f : 𝓢(Points k,ℂ)) (v x : Points k) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (slope f v) x‖ ≤
      ‖v‖ * ‖iteratedFDeriv ℝ (n+1) f x‖ := by
  let M := ContinuousLinearMap.apply ℝ ℂ v
  have hm : ‖M‖ ≤ ‖v‖ := M.opNorm_le_bound (norm_nonneg _) fun L =>
    (L.le_opNorm v).trans_eq (mul_comm _ _)
  have he : ⇑(slope f v) = M ∘ fderiv ℝ f := rfl
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := (f.smooth ⊤).fderiv_right (by simp)
  rw [he,← norm_iteratedFDeriv_fderiv,
    M.iteratedFDeriv_comp_left hd.contDiffAt (by exact_mod_cast le_top)]
  exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans
    (mul_le_mul_of_nonneg_right hm (norm_nonneg _))

lemma Controls.slope (h : Controls d (m+1) f K) (v : Points k) :
    Controls d m (Cubes.slope f v) (K*‖v‖) := by
  intro n hn x
  refine (mul_le_mul_of_nonneg_left (slope_estimate _ _ x n) (by positivity)).trans ?_
  rw [mul_comm ‖v‖,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h _ (Nat.succ_le_succ hn) _) (norm_nonneg _)

end ChargeLimit.Cubes
