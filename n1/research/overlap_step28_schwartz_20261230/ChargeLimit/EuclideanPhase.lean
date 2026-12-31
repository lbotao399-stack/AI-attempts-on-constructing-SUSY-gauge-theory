import ChargeLimit.TubePhase

/-! Euclidean phase in cycles. In the target convention earlier
times are negative. Such times produce decay at positive energy. -/
noncomputable section
open Paper Complex
open scoped Real ContDiff
namespace ChargeLimit.Tubes
open Ordered

def singlePhase (x p : X) : ℂ :=
  2*π*I * ∑ μ : Fin 4, (if μ = 3 then -I*(x 3:ℂ) else (x μ:ℂ)) * (p μ:ℂ)

lemma phase_split (x p : X) :
    singlePhase x p =
      2*π * ((x 3:ℂ)*p 3 + I * ∑ μ : Fin 3, (x μ.castSucc:ℂ)*p μ.castSucc) := by
  rw [singlePhase,Fin.sum_univ_castSucc]
  have hn (i : Fin 3) : i.castSucc ≠ 3 := Fin.castSucc_ne_last i
  simp only [hn,if_false,if_true,show Fin.last 3 = 3 from rfl]
  linear_combination -2*(π:ℂ)*(x 3:ℂ)*p 3 * I_sq

lemma singlePhase_re (x p : X) : (singlePhase x p).re = 2*π*(x 3*p 3) := by
  rw [phase_split]
  simp [mul_re,mul_im,im_sum]

lemma singlePhase_smul (s : ℝ) (x p : X) : singlePhase (s • x) p = singlePhase x (s • p) := by
  simp only [phase_split,PiLp.smul_apply,smul_eq_mul,ofReal_mul]
  congr 2
  · ring
  · congr 1
    exact Finset.sum_congr rfl fun μ _ => by ring

lemma phase_contDiff :
    ContDiff ℝ ∞ (fun z : X × X => singlePhase z.1 z.2) := by
  have h (i : Fin 4) : ContDiff ℝ ∞ (fun x : X => (x i:ℂ)) :=
    ofRealCLM.contDiff.comp (PiLp.proj 2 (fun _ : Fin 4 => ℝ) i : X →L[ℝ] ℝ).contDiff
  simp only [phase_split]
  exact contDiff_const.mul (((h 3).comp contDiff_fst |>.mul ((h 3).comp contDiff_snd)).add
    (contDiff_const.mul (ContDiff.sum fun i _ => ((h i.castSucc).comp contDiff_fst).mul
      ((h i.castSucc).comp contDiff_snd))))

lemma exponent_euclidean {k : ℕ} (x : Points k) (p : Bundle k) :
    exponent k (Paper.euclidean x) p = ∑ j, singlePhase (x j) (p j) := by
  simp only [exponent_apply,Paper.euclidean,singlePhase,Finset.mul_sum]

end ChargeLimit.Tubes
