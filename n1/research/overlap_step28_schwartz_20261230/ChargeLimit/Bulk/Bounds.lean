import ChargeLimit.Bulk.Log

/-! Both partition functions have the same extensive logarithmic term. The two remaining logarithms carry absolute coefficients. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Minor (fermionic bosonic loss)
open Force (action faces)
variable {N : ℕ+} {β r t d A B K C z a b q : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)}

structure Estimates (c : SU2 → ℝ) where
  threshold : ℝ
  large : 1 ≤ threshold
  K : ℝ
  pos : 0 < K
  bound : ∀ (N : ℕ+) {β : ℝ}, threshold ≤ β →
    bulkTerm N β - K * count N - 3/2*Real.log β ≤ Real.log (fermionic N β c) ∧
    Real.log (bosonic N β c) ≤ bulkTerm N β + K * count N + 9/2*Real.log β

theorem pressure (hc : IsCutoff c) : Nonempty (Estimates c) := by
  obtain ⟨d,A,hd,ha,hl⟩ := lower hc
  obtain ⟨u,B,hu,hb,ht⟩ := upper hc
  let K := |Real.log A| + |Real.log B| + 1
  refine ⟨⟨max 1 (((min d u)⁻¹)^2),le_max_left _ _,K,by unfold K; positivity,?_⟩⟩
  intro N β h
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
  obtain ⟨r,hr,he,hs,hz⟩ := radius (lt_min hd hu) h₁ h₂
  have hp := zero_lt_one.trans_le h₁
  have hf := factor_pos N β
  obtain ⟨h₃,h₄⟩ := Minor.comparison N β hc
  have hw := h₃.trans_le h₄
  constructor
  · have hh := Real.log_le_log (by positivity)
      (hl N β r hp hr he (le_min_iff.mp hs).1)
    rw [Real.log_mul (by positivity) (by positivity),core_log N ha hr hz,
      Real.log_pow,hz] at hh
    have hk : -K ≤ Real.log A := by unfold K; linarith [neg_abs_le (Real.log A),abs_nonneg (Real.log B)]
    push_cast at hh
    linarith only [hh,mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α:=ℝ) (count N))]
  have hh := Real.log_le_log (by positivity)
    (ht N β r hp hr he (le_min_iff.mp hs).2)
  rw [Real.log_mul hw.ne' (by positivity),core_log N hb hr hz,Real.log_pow,hz] at hh
  have hk : Real.log B ≤ K := by unfold K; linarith [le_abs_self (Real.log B),abs_nonneg (Real.log A)]
  push_cast at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg (α:=ℝ) (count N))]

end ChargeLimit.Bulk
