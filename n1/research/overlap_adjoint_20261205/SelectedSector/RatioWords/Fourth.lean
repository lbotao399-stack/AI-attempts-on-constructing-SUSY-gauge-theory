import RatioWords.Small

/-! Take the fourth root with the numerical per-term constant displayed. This step includes the empty selection and zero coefficients. -/
namespace XuGap.RatioWords
noncomputable section
open scoped BigOperators

open Step17Source.Occupied.Marked
open Matrix ActualPhysicalWindowResidual851 ActualRatioEndpointEnvelope851
open WindowJets (Bounds Geometry decay)
variable {G I Γ : Type} {A E : Matrix G G ℝ} {d : G → G → ℝ}
  {σ P Q e a t L H K : ℝ}
open MeasureTheory
open scoped ENNReal
variable [Fintype Γ]
variable {B : ℝ}

theorem absorb (x : Γ → ℝ) (hx : ∀ i, x i ≤ 1) (hK : 0 < K) :
    (∏ i, x i)^4 * Real.exp ((8+16*K*2)*(∑ i, x i)) ≤
      (∏ i, Real.exp (2+8*K)*x i)^4 := by
  have h : (∑ i, x i) ≤ (Fintype.card Γ : ℝ) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hx i)
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,mul_pow,mul_comm,
    ← Real.exp_nat_mul,← Real.exp_nat_mul]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 8+16*K*2 by positivity)]

theorem fourth {X : Type} [MeasurableSpace X] (ν : Measure X) (f : X → ℂ)
    (hB : 0 ≤ B) (h : (∫⁻ z, ENNReal.ofReal (‖f z‖^4) ∂ν) ≤ ENNReal.ofReal (B^4)) :
    eLpNorm f 4 ν ≤ ENNReal.ofReal B := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  have eq : (4 : ℝ≥0∞).toReal = ((4:ℕ):ℝ) := by norm_num
  simp_rw [eq,ENNReal.rpow_natCast,← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _)]
  apply (ENNReal.rpow_le_rpow h (by positivity : (0:ℝ) ≤ 1/((4:ℕ):ℝ))).trans_eq
  rw [ENNReal.ofReal_pow hB,← ENNReal.rpow_natCast_mul]
  norm_num

end
end XuGap.RatioWords
#print axioms XuGap.RatioWords.absorb
#print axioms XuGap.RatioWords.fourth
