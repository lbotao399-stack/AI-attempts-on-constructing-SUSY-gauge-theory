import RatioSupport.Coefficients

/-! An arbitrary fixed halo leaves a positive part of the exponential decay after paying both the connected cover and the choice of the initial coordinate. -/
namespace XuGap.RatioSupport
noncomputable section
open scoped BigOperators

open Filter Topology
variable {H : ℕ} {σ α u V S R L P a b τ : ℝ}

def weight (σ : ℝ) (H : ℕ) := σ/(400*((H:ℝ)+1))

theorem rate (hσ : 0 < σ) (H : ℕ) :
    0 < weight σ H ∧ weight σ H < σ/4 ∧ weight σ H * H ≤ σ/400 := by
  unfold weight
  refine ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr ?_,?_⟩
  · nlinarith only [hσ,mul_nonneg hσ.le (Nat.cast_nonneg (α:=ℝ) H)]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

theorem extract (hσ : 0 < σ) (hR : 0 ≤ R) (hS : 0 ≤ S) (hV : 0 ≤ V)
    (hL : 0 ≤ L) (hP : 0 ≤ P) (ha : 0 ≤ a) (hb : 0 ≤ b) (H : ℕ) :
    Real.exp (weight σ H*H*R) * (V * front u (L*Real.exp (-(σ/100)*R)) P a
      (b*Real.exp (-(σ/50)*R)) S) ≤
        (V*front u L P a b S) * Real.exp (-(σ/400)*R) * Real.exp (-(σ/200)*R) := by
  have v : Real.exp (-(σ/50)*R) ≤ Real.exp (-(σ/100)*R) :=
    Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hσ.le hR])
  have f : front u (L*Real.exp (-(σ/100)*R)) P a (b*Real.exp (-(σ/50)*R)) S ≤
      front u L P a b S * Real.exp (-(σ/100)*R) := by
    unfold front
    apply le_trans (b:=Real.exp u*(L*Real.exp (-(σ/100)*R)) +
      4*(Real.exp u*P)*((Real.exp u*(b*Real.exp (-(σ/100)*R))*S)*(Real.exp u*a*S)))
    · gcongr
    exact le_of_eq (by ring)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left f hV) (Real.exp_nonneg _)).trans ?_
  rw [← mul_assoc V,mul_left_comm,mul_assoc (V*_),← Real.exp_add,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hV (front_nn hL hP ha hb hS))
  exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right (rate hσ H).2.2 hR])

end
end XuGap.RatioSupport
#print axioms XuGap.RatioSupport.weight
#print axioms XuGap.RatioSupport.rate
#print axioms XuGap.RatioSupport.extract
