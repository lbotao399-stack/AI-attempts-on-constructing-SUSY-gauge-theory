import HeatPeak

/-!
# Normalization at the selected physical energy and decay in each fixed interval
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

variable {R : ℝ → ℝ → H →L[ℂ] H} {t T δ C p : ℝ} {b : ℕ}

def heatWord (R : ℝ → ℝ → H →L[ℂ] H) (t T : ℝ) (j : ℕ) : H →L[ℂ] H :=
  star (R t ((1+(j:ℝ))*T))

def heatScaled (R : ℝ → ℝ → H →L[ℂ] H) (t T : ℝ) (j : ℕ) : H →L[ℂ] H :=
  (↑‖R t T‖⁻¹ : ℂ) • heatWord R t T j

omit [CompleteSpace H] in
theorem heat_positive (a : heatSelection R δ b t T) : 0 < ‖R t T‖ :=
  (Real.exp_pos _).trans a.2.2.2.1

theorem heat_unit (a : heatSelection R δ b t T) : ‖heatScaled R t T 0‖ = 1 := by
  simp only [heatScaled,heatWord,Nat.cast_zero,add_zero,one_mul,norm_smul,
    norm_star,Complex.norm_real,norm_inv,Real.norm_of_nonneg (norm_nonneg _)]
  exact inv_mul_cancel₀ (heat_positive a).ne'

theorem heat_lift_growth (hc : heatCompatible S R) (a : heatSelection R δ b t T) :
    LiftGrowth (S.cut T) (heatScaled R t T) b 2 := by
  have ht := zero_lt_one.trans_le a.2.1
  refine ⟨by norm_num,?_,?_⟩
  · have e := congrArg star (hc t a.1 T T ht le_rfl)
    rw [star_mul,star_mul,show star (S.cut T) = S.cut T from heat_hermitian S T,← mul_assoc] at e
    simp only [heatScaled,heatWord,Nat.cast_zero,add_zero,one_mul,mul_smul_comm,
      smul_mul_assoc,e]
  intro j
  rw [heatScaled,heatWord,norm_smul,norm_star,Complex.norm_real,norm_inv,
    Real.norm_of_nonneg (norm_nonneg _),inv_mul_le_iff₀ (heat_positive a)]
  exact (a.2.2.2.2 (1+j) (by simp)).trans_eq (by ring)

theorem heat_scaled_vacuum (a : heatSelection R δ b t T)
    (h : ∀ K : ℝ, 1 ≤ K →
      ‖R t K Ω‖ ≤ Real.exp (Real.exp (-t/2)*K) * (C * Real.exp (-p*t))) (j : ℕ) :
    ‖star (heatScaled R t T j) Ω‖ ≤
      (Real.exp (1+(j:ℝ))*C) * Real.exp ((δ-p)*t) := by
  have hj : 1 ≤ 1+(j:ℝ) := by simp
  have hK := one_le_mul_of_one_le_of_one_le hj a.2.1
  have u : Real.exp (-t/2)*T ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left a.2.2.1 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_one_iff]
    linarith [a.1]
  have k := h _ hK
  have c : 0 ≤ C * Real.exp (-p*t) :=
    nonneg_of_mul_nonneg_right ((norm_nonneg _).trans k) (Real.exp_pos _)
  have g : Real.exp (-t/2)*((1+(j:ℝ))*T) ≤ 1+(j:ℝ) := by
    rw [mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) u
  rw [heatScaled,heatWord,star_smul,star_star,ContinuousLinearMap.smul_apply,norm_smul,
    norm_star,Complex.norm_real,norm_inv,Real.norm_of_nonneg (norm_nonneg _)]
  have v := one_div_le_one_div_of_le (Real.exp_pos _) a.2.2.2.1.le
  rw [one_div,one_div] at v
  refine (mul_le_mul v k (norm_nonneg _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr g) c) (by positivity)).trans_eq ?_
  rw [← Real.exp_neg,show (δ-p)*t = -(-δ*t) + -p*t by ring,Real.exp_add (-(-δ*t)) (-p*t)]
  ring

theorem heat_fixed_decay {u E : ℕ → ℝ} (hg : S.cut 0 Ω = Ω)
    (hc : heatCompatible S R) (h : heatBound S Ω R C p) (hd : δ < p)
    (ha : ∀ i, heatSelection R δ b (u i) (E i)) (hu : Tendsto u atTop atTop)
    (j : ℕ) : Tendsto (fun i => ‖star (heatScaled R (u i) (E i) j) Ω‖) atTop (𝓝 0) := by
  have e := ((trace_exponential (sub_neg.mpr hd)).comp hu).const_mul (Real.exp (1+(j:ℝ))*C)
  rw [mul_zero] at e
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hu.eventually (heat_vacuum_bound hg hc h)] with i hi
  exact heat_scaled_vacuum (ha i) hi j

#print axioms XuGap.EnergyUnits.heat_positive
#print axioms XuGap.EnergyUnits.heat_unit
#print axioms XuGap.EnergyUnits.heat_lift_growth
#print axioms XuGap.EnergyUnits.heat_scaled_vacuum
#print axioms XuGap.EnergyUnits.heat_fixed_decay

end EnergyUnits
end XuGap
