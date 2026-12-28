import HeatPower

/-!
# Polynomial energy weights and the high part of one dyadic increment
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}

def heatWeight (l : ℕ) (p : FourMomentum) : ℂ :=
  ↑((1+max p.1 0)^l)⁻¹

theorem heat_weight_point (l : ℕ) (p : FourMomentum) :
    ‖heatWeight l p‖ = ((1+max p.1 0)^l)⁻¹ := by
  have h := le_max_right p.1 0
  simp only [heatWeight,Complex.norm_real,norm_inv,Real.norm_of_nonneg (by positivity :
    0 ≤ (1 + max p.1 0)^l)]

theorem heat_weight_unit (l : ℕ) (p : FourMomentum) : ‖heatWeight l p‖ ≤ 1 := by
  rw [heat_weight_point]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [le_max_right p.1 0]))

theorem heat_weight_symbol (l : ℕ) : BoundedSymbol (heatWeight l) :=
  ⟨by unfold heatWeight; fun_prop,1,heat_weight_unit l⟩

def heatDamp (S : JointSpectrum H) (l : ℕ) := S.read (heatWeight l)

omit [CompleteSpace H] in
theorem heat_damp_contract (S : JointSpectrum H) (l : ℕ) : ‖heatDamp S l‖ ≤ 1 :=
  S.cost (heat_weight_symbol _) _ (heat_weight_unit _)

omit [CompleteSpace H] in
theorem heat_weight_comm (S : JointSpectrum H) (l : ℕ) (K : ℝ) :
    heatDamp S l * S.cut K = S.cut K * heatDamp S l :=
  (S.cut_comm (heat_weight_symbol l) K).eq

omit [CompleteSpace H] in
theorem heat_damp_high (S : JointSpectrum H) (l : ℕ) {K : ℝ} (hk : 0 < K) :
    ‖heatDamp S l - heatDamp S l * S.cut K‖ ≤ (K^l)⁻¹ := by
  have a := heat_weight_symbol l
  have b := energySymbol_bounded K
  rw [heatDamp,JointSpectrum.cut,← S.mul a b,← S.sub a (a.product b)]
  apply S.cost (a.diff (a.product b))
  intro p
  by_cases h : p.1 ≤ K
  · simp only [energySymbol,if_pos h,mul_one,sub_self,norm_zero]
    positivity
  rw [energySymbol,if_neg h,mul_zero,sub_zero,heat_weight_point]
  have k : K ≤ 1 + max p.1 0 := by linarith [le_max_left p.1 0]
  have e := one_div_le_one_div_of_le (by positivity : 0 < K^l)
    (pow_le_pow_left₀ hk.le k l)
  simpa only [one_div] using e

omit [CompleteSpace H] in
theorem heat_damp_step (S : JointSpectrum H) (l : ℕ) {K : ℝ} (hk : 0 < K)
    (X : H →L[ℂ] H) :
    ‖heatDamp S l * X * heatDamp S l -
        heatDamp S l * (S.cut K * X * S.cut K) * heatDamp S l‖ ≤
      2 * (K^l)⁻¹ * ‖X‖ := by
  let W := heatDamp S l
  let P := S.cut K
  have hw := heat_damp_contract S l
  have hh := heat_damp_high S l hk
  have hP : ‖W * P‖ ≤ 1 := (norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (S.cut_band _).contraction).trans hw)
  have e : W * X * W - W * (P * X * P) * W =
      (W - W*P) * X * W + W*P * X * (W - W*P) := by
    simp only [sub_mul,mul_sub,mul_assoc,show P*W = W*P from (heat_weight_comm S l K).symm]
    abel
  rw [e]
  have h₁ : ‖(W-W*P) * X * W‖ ≤ (K^l)⁻¹ * ‖X‖ :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hw).trans
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))))
  have h₂ : ‖W*P * X * (W-W*P)‖ ≤ ‖X‖ * (K^l)⁻¹ :=
    (norm_mul_le _ _).trans (mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hP))
        hh (norm_nonneg _) (norm_nonneg _))
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

#print axioms XuGap.EnergyUnits.heat_weight_point
#print axioms XuGap.EnergyUnits.heat_weight_unit
#print axioms XuGap.EnergyUnits.heat_weight_symbol
#print axioms XuGap.EnergyUnits.heat_damp_contract
#print axioms XuGap.EnergyUnits.heat_weight_comm
#print axioms XuGap.EnergyUnits.heat_damp_high
#print axioms XuGap.EnergyUnits.heat_damp_step

end EnergyUnits
end XuGap
