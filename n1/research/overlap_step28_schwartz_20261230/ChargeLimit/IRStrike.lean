import ChargeLimit.IRFour
import ChargeLimit.IRGap

/-! The unsmeared Wilson vertex and its chirality at zero momentum. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Infrared

open Matrix
open Dispersion (Spin Momentum Phase phase defect sine mass energy)
open Screening (offset spin prod)
variable {i j : Fin 4} {r s t : ℝ} {u v : Space}
open Screening (L strike grade crossing)
open Annulus (axis)

lemma strike_one (i : Fin 4) : strike i 1 1 = prod (gamma i) L := by
  simp only [strike,strike.stepB,Pi.one_apply,one_smul,star_one,add_neg_cancel,
    smul_zero,neg_zero,zero_add,sub_neg_eq_add]
  rw [← two_smul ℝ,smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul,
    Screening.spin_left,Matrix.mul_one]

lemma gamma_five (i : Fin 4) : gammaFive * gamma i = -(gamma i * gammaFive) := by
  have h : gammaFive * dirac (axis i) = -(dirac (axis i) * gammaFive) := slash_five _
  rw [dirac_axis,mul_smul_comm,smul_mul_assoc,← smul_neg] at h
  exact smul_right_injective Spin Complex.I_ne_zero h

lemma twist (i : Fin 4) :
    gammaFive * gamma i * gammaFive = -(gamma i) := by
  rw [gamma_five,neg_mul,mul_assoc,five_sq,Matrix.mul_one]

lemma h_one : Screening.h 1 = -gammaFive := by
  have hs : slash 0 = 0 := by simp [slash]
  rw [Screening.h,Dispersion.block,at_one.1,at_one.2.1,hs,add_zero,neg_smul,one_smul,
    mul_neg,Matrix.mul_one]

lemma cross_zero (i : Fin 4) : crossing 1 1 (strike i 1 1) = 0 := by
  rw [Screening.crossing,strike_one,h_one,Screening.grade,Screening.spin_left,Screening.spin_right,
    Screening.spin_left,← Screening.prod_add,mul_neg,twist,neg_neg,neg_mul,← mul_assoc,
    five_sq,Matrix.one_mul,add_neg_cancel]
  simp [Screening.prod]

end ChargeLimit.Infrared
