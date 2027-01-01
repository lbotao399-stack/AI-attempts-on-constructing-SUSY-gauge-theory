import ChargeLimit.CurvatureZero
import ChargeLimit.CurvatureDensity

/-! One pair costs the geometric mean of the vacuum density and the
zero-index envelope. Two pairs also see the charged part of the second response. -/
noncomputable section
open Paper MeasureTheory Filter
namespace ChargeLimit.Curvature
open ScalarMass (term source matrix pairsCount Priced term_nonneg term_integrable)
open Neutral (reading)
open Contact (weighted)
open Finite (IndexWindow)
open Minor (fermionic)
variable {N : ℕ+} {β b : ℝ} {κ : SU2 → ℝ} {U : GaugeField (N*2)} {j : ℕ}
  {O : GaugeField (N*2) → Grassmann N}

def full (β : ℝ) (κ : SU2 → ℝ) (U : GaugeField (N*2)) :=
  term β κ 0 U + (term β κ 2 U - Neutral.second (pairsCount N) * term β κ 0 U)

theorem priced (hc : IsCutoff κ)
    (hp : ∀ U, wilsonWeight β κ U ≠ 0 → Priced j (O U) b) (hu : 0 < term β κ 0 U) :
    ‖weighted β κ O U / massIntegral N‖ ≤
      term β κ 0 U * (Real.sqrt (1+profile U) ^ j * b) := by
  obtain ⟨h₀,h₁,h₂⟩ := regular hc hu
  have hv := (wilsonFamily N β hc).regular U h₀
  have hn : 0 ≤ wilsonWeight β κ U := (wilsonFamily N β hc).nonneg U
  rw [weighted,mul_div_assoc,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn,
    Neutral.zero_eq β hc,MassBound.marginal,mul_assoc (wilsonWeight β κ U)]
  exact mul_le_mul_of_nonneg_left (controlled (opposite N) hv h₁ h₂ (hp U h₀)) hn

theorem one_pair (hc : IsCutoff κ) (hw : IndexWindow N κ) (hb : 0 ≤ b)
    (hp : ∀ U, wilsonWeight β κ U ≠ 0 → Priced 1 (O U) b) (U : GaugeField (N*2)) :
    ‖weighted β κ O U / massIntegral N‖ ≤
      Real.sqrt (term β κ 0 U * (term β κ 0 U + response β κ U)) * b := by
  rcases (term_nonneg β hc 0 U).eq_or_lt with he|hu
  · rw [← he,zero_mul,Real.sqrt_zero,zero_mul]
    exact (zero hc hw hb hp he.symm).1 rfl
  have e : term β κ 0 U * (term β κ 0 U + response β κ U) =
      (term β κ 0 U)^2 * (1 + profile U) := by rw [(on_vacuum hc hw hu).2.1]; ring
  rw [e,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hu.le,mul_assoc]
  simpa only [pow_one] using priced hc hp hu

theorem two_pairs (hc : IsCutoff κ) (hw : IndexWindow N κ) (hb : 0 ≤ b)
    (hp : ∀ U, wilsonWeight β κ U ≠ 0 → Priced 2 (O U) b) (U : GaugeField (N*2)) :
    ‖weighted β κ O U / massIntegral N‖ ≤ full β κ U * b := by
  rcases (term_nonneg β hc 0 U).eq_or_lt with he|hu
  · rw [full,← he,mul_zero,sub_zero,zero_add]
    exact (zero hc hw hb hp he.symm).2 rfl
  obtain ⟨hz,he,_⟩ := on_vacuum hc hw hu
  rw [response,Neutral.weight_eq β hc hw,if_pos (zero_index hc hw hu)] at he
  rw [full,he,← mul_one_add,mul_assoc,← Real.sq_sqrt (show 0 ≤ 1 + profile U by positivity)]
  exact priced hc hp hu

end ChargeLimit.Curvature
