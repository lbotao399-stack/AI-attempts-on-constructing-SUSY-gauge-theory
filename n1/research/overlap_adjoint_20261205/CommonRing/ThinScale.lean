import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Curl (7), (16)–(18). The inverse loss acts once on the two rotated external labels and once on the projected output. -/
noncomputable section
open Filter Topology
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 1800000

variable {D : Type*} {l : Filter D} {M : D → ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def ThinError (l : Filter D) (M : D → ℝ) (a : D → E) : Prop :=
  ∃ C : ℝ, ∀ᶠ n in l, ‖a n‖ ≤ C * M n ^ ((-91:ℝ)/100)

theorem ThinError.scaled (hM : Tendsto M l atTop) {a : D → E} (h : ThinError l M a) :
    Tendsto (fun n => ((M n ^ ((6:ℝ)/100):ℝ):ℂ) • a n) l (𝓝 0) := by
  obtain ⟨C,hc⟩ := h
  have t := ((tendsto_rpow_neg_atTop (show 0 < (85:ℝ)/100 by norm_num)).comp hM).const_mul C
  rw [mul_zero] at t
  refine squeeze_zero_norm' ?_ t
  filter_upwards [hM.eventually (eventually_gt_atTop 0),hc] with n hn ha
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hn _)]
  refine (mul_le_mul_of_nonneg_left ha (Real.rpow_nonneg hn.le _)).trans_eq ?_
  rw [mul_left_comm,← Real.rpow_add hn,show (6:ℝ)/100 + -91/100 = -(85/100) by norm_num]
  rfl

theorem thin_scale_lower (m : ℝ) (hm : 0 < m)
    (phase b f : ℂ) (hu : ‖phase‖ = 1)
    (x : E) (b₀ f₀ c : ℝ) (hf : 0 ≤ f₀) (hc : 0 ≤ c)
    (h1 : b₀ * m ^ ((-2:ℝ)/100) ≤ ‖b‖)
    (h2 : f₀ * m ^ ((-102:ℝ)/100) ≤ ‖f‖)
    (h3 : c * m ^ ((-52:ℝ)/100) ≤ ‖x‖) :
    b₀ * f₀ * c ≤
      ‖((m ^ ((6:ℝ)/100):ℝ):ℂ) • (((m * m ^ ((1:ℝ)/2):ℝ):ℂ) * phase * b * f) • x‖ := by
  simp only [norm_smul,norm_mul,hu,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hm,abs_of_pos (Real.rpow_pos_of_pos hm _)]
  rw [← mul_assoc,← mul_assoc,← mul_assoc]
  refine le_trans ?_ (mul_le_mul (mul_le_mul
    (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (by positivity) (by positivity))
    h3 (by positivity) (by positivity))
  have r : m ^ ((6:ℝ)/100) * m * m ^ ((1:ℝ)/2) * m ^ ((-2:ℝ)/100) *
      m ^ ((-102:ℝ)/100) * m ^ ((-52:ℝ)/100) = 1 := by
    nth_rw 2 [← Real.rpow_one m]
    rw [← Real.rpow_add hm,← Real.rpow_add hm,← Real.rpow_add hm,← Real.rpow_add hm,
      ← Real.rpow_add hm]
    norm_num
  exact le_of_eq (by
    calc
      _ = b₀ * f₀ * c * 1 := (mul_one _).symm
      _ = _ := by
        conv => lhs; rw [← r]
        ring)

#print axioms XuGap.NativeSchwartz.ThinError
#print axioms XuGap.NativeSchwartz.ThinError.scaled
#print axioms XuGap.NativeSchwartz.thin_scale_lower
end XuGap.NativeSchwartz
