import ComponentBound.Blocks

/-! Simultaneous delay for the tail, an arbitrary fixed polynomial mark in the comparison logarithm, and the complex disk. The quantifiers precede the period, the order and all support lists. -/
namespace XuGap.ComponentBound
noncomputable section
open scoped BigOperators

open Filter Topology SeedBudget
variable {p : Comparison} {g₀ g r t K μ η : ℝ} {β : ℂ}

theorem exp_cost {B R : ℝ} (he : 0 < η)
    (h : B ≤ η/(64*K)*R^2) :
    Real.exp (-R^2/(64*K))*B ≤ η := by
  rw [neg_div,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
  have a := Real.add_one_le_exp (R^2/(64*K))
  calc
    _ ≤ η/(64*K)*R^2 := h
    _ = R^2/(64*K)*η := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) he.le

def Room (l : ℕ) (K η R r μ c ε M : ℝ) : Prop :=
  12*K ≤ R^2 ∧ μ ≤ R^2/(64*K) ∧ Real.exp (-R^2/(64*K))*blocks l r ≤ η ∧
    rate l c ε M r ≤ η

theorem delay (p : Comparison) (l : ℕ) (c A : ℝ) (k : ℕ) {ε : ℝ}
    (hk : 0 < K) (he : 0 < η) (hs : 0 < ε) :
    ∀ᶠ g₀ : ℝ in 𝓝[>] 0, ∀ {g r t μ : ℝ} {β : ℂ}, Band p g₀ g r t β →
      μ ≤ A*(Real.log ((g₀^2)⁻¹))^k →
      Room l K η (t/(32*g)) r μ c ε ((g₀^2)⁻¹) := by
  have a : Tendsto (fun g₀ : ℝ => (g₀^2)⁻¹) (𝓝[>] 0) atTop := by
    simpa only [Function.comp_def,inv_pow] using
      (tendsto_pow_atTop (n := 2) (by decide)).comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  filter_upwards [a.eventually (late l c hs he),logs.eventually (eventually_ge_atTop 1),
    threshold p (12*K) 0 (by norm_num : (0:ℝ)<1), threshold p A k
      (show 0 < 1/(64*K) by positivity),threshold p (4*(l:ℝ)^4*5^4) 8
      (show 0 < η/(64*K) by positivity)] with g₀ h₀ hx ht hm hb
  intro g r t μ β b hμ
  refine ⟨?_,?_,exp_cost he ((poly l hx b.radius b.r_hi).trans (hb b)),h₀ r b.radius b.r_hi⟩
  · simpa only [pow_zero,mul_one,one_mul] using ht b
  · refine hμ.trans ((hm b).trans_eq ?_)
    ring

end
end XuGap.ComponentBound
#print axioms XuGap.ComponentBound.exp_cost
#print axioms XuGap.ComponentBound.Room
#print axioms XuGap.ComponentBound.delay
