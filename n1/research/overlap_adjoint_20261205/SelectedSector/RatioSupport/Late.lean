import RatioSupport.Period

/-! One threshold works for all periods, sites, injections and label lengths. The fixed exponential in the channel length is paid before summing the chain. -/
namespace XuGap.RatioSupport
noncomputable section
open scoped BigOperators

open Filter Topology
variable {H : ℕ} {σ α u V S R L P a b τ ε : ℝ}

theorem fade (hσ : 0 < σ) (C : ℝ) :
    Tendsto (fun r : ℝ => C*Real.exp (-σ*r)) atTop (𝓝 0) := by
  simpa only [Function.comp_def,id_eq,← neg_mul,mul_zero] using
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hσ)).const_mul C

theorem late (hσ : 0 < σ) (hε : 0 < ε) (hS : 0 ≤ S) (hV : 0 ≤ V)
    (hL : 0 ≤ L) (hP : 0 ≤ P) (ha : 0 ≤ a) (hb : 0 ≤ b) (H : ℕ) (u α : ℝ) :
    ∀ᶠ R : ℝ in atTop, 1 ≤ R ∧ α ≤ (σ/4-weight σ H)*R ∧
      Real.exp u*(b*Real.exp (-(σ/50)*R))*S ≤ 1/2 ∧
      Real.exp (weight σ H*H*R) * (V * front u (L*Real.exp (-(σ/100)*R)) P a
        (b*Real.exp (-(σ/50)*R)) S) ≤ ε*Real.exp (-(σ/200)*R) := by
  have h := fade (by positivity : 0 < σ/50) (Real.exp u*b*S)
  have k := fade (by positivity : 0 < σ/400) (V*front u L P a b S)
  have q := sub_pos.mpr (rate hσ H).2.1
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (α/(σ/4-weight σ H)),
    h.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),k.eventually_lt_const hε] with R p j l s
  refine ⟨p,(div_le_iff₀' q).mp j,?_,(extract hσ (zero_le_one.trans p) hS hV hL hP ha hb H).trans
    (mul_le_mul_of_nonneg_right s.le (Real.exp_nonneg _))⟩
  exact le_trans (le_of_eq (by ring)) l.le

end
end XuGap.RatioSupport
#print axioms XuGap.RatioSupport.fade
#print axioms XuGap.RatioSupport.late
