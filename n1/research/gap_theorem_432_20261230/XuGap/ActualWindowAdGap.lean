import XuGap.SchwartzBlock
import XuGap.Transfer
import XuGap.TransferKernel

noncomputable section

open scoped ComplexConjugate

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem actualWindow_ad_gap (A R S : H →L[ℂ] H) (d : ℝ)
    (hR : ‖R‖≤2) (hS : ‖S‖≤2) :
    (|d|-4)*‖A‖≤‖(d:ℂ) • A+R*A-A*S‖ := by
  have h : (d:ℂ) • A=((d:ℂ) • A+R*A-A*S)-(R*A)+A*S := by abel
  have hn : ‖(d:ℂ) • A‖≤‖(d:ℂ) • A+R*A-A*S‖+‖R*A‖+‖A*S‖ := by
    conv_lhs => rw [h]
    exact (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
  have hsm : ‖(d:ℂ) • A‖ = |d| * ‖A‖ := by
    rw [norm_smul (d:ℂ) A, Complex.norm_real, Real.norm_eq_abs]
  rw [hsm] at hn
  have hr : ‖R*A‖≤2*‖A‖ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg A))
  have hs : ‖A*S‖≤2*‖A‖ := (norm_mul_le _ _).trans (by
    rw [mul_comm ‖A‖ ‖S‖]
    exact mul_le_mul_of_nonneg_right hS (norm_nonneg A))
  linarith only [hn,hr,hs, show (|d|-4)*‖A‖=|d| *‖A‖-4*‖A‖ by ring]

open MeasureTheory

open scoped SchwartzMap

theorem actualWindow_timeAction_lower (R S : H →L[ℂ] H) (d : ℝ)
    (hR : ‖R‖≤2) (hS : ‖S‖≤2) (A : H →L[ℂ] H) :
    (|d|-4)*‖A‖≤‖timeAction 1 ((d:ℂ) • 1+R) S A‖ := by
  rw [timeAction_norm 1 _ _ _ zero_le_one,one_mul,add_mul,smul_mul_assoc,one_mul]
  exact actualWindow_ad_gap A R S d hR hS

variable [CompleteSpace H]

theorem actualWindow_schwartz_row (R S : H →L[ℂ] H) (d : ℝ)
    (hR : ‖R‖≤2) (hS : ‖S‖≤2)
    (f : 𝓢(Momentum,ℂ)) (v : Momentum)
    (U : Momentum→H →L[ℂ] H) {M : ℝ}
    (hu : Continuous U) (hm : ∀ x, ‖U x‖≤M)
    (hd : ∀ x, HasLineDerivAt ℝ U (timeAction 1 ((d:ℂ) • 1+R) S (U x)) x v)
    (N : ℕ) :
    (1+|d|)^N*‖∫ x, f x • U x‖ ≤
      9^N*weightIntegral (volume : Measure Momentum)*blockTest volume v N f*M := by
  let g := ((LineDeriv.lineDerivOpCLM ℂ 𝓢(Momentum,ℂ) v)^N) f
  have hM : 0≤M := (norm_nonneg (U 0)).trans (hm 0)
  have hw := weightIntegral_nonneg (volume : Measure Momentum)
  have htest0 : smearTest volume f ≤ blockTest volume v N f := by
    change smearTest volume f ≤ smearTest volume f+smearTest volume g
    exact le_add_of_nonneg_right (apply_nonneg _ _)
  have htest1 : smearTest volume g ≤ blockTest volume v N f := by
    change smearTest volume g ≤ smearTest volume f+smearTest volume g
    exact le_add_of_nonneg_left (apply_nonneg _ _)
  rcases le_total |d| 8 with hh | hh
  · have h1 : (1+|d|)^N≤(9:ℝ)^N := pow_le_pow_left₀ (by positivity) (by linarith) _
    refine (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans ?_
    calc
      _ ≤ 9^N*((∫ x, ‖f x‖)*M) := mul_le_mul_of_nonneg_left
        (convolution_L1 volume f f.integrable hm) (by positivity)
      _ ≤ 9^N*(weightIntegral volume*blockTest volume v N f*M) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ((schwartz_L1 volume f).trans
            (mul_le_mul_of_nonneg_left htest0 hw)) hM) (by positivity)
      _ = _ := by ring
  · have h1 : (1+|d|)^N≤(9*(|d|-4))^N := pow_le_pow_left₀ (by positivity) (by linarith) _
    rw [mul_pow] at h1
    refine (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    calc
      _ ≤ 9^N*((∫ x, ‖g x‖)*M) := mul_le_mul_of_nonneg_left
        (schwartz_transfer volume f _ (by linarith : 0≤|d|-4)
          (actualWindow_timeAction_lower R S d hR hS) hu hm hd N) (by positivity)
      _ ≤ 9^N*(weightIntegral volume*blockTest volume v N f*M) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ((schwartz_L1 volume g).trans
            (mul_le_mul_of_nonneg_left htest1 hw)) hM) (by positivity)
      _ = _ := by ring

end XuGap
