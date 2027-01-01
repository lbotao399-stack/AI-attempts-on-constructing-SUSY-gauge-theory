import ChargeLimit.CurvaturePrice
import ChargeLimit.NeutralPressure

/-! The centered zero-index coefficient is the exact spectral response
times the vacuum wherever the latter is positive. Singular backgrounds are retained. -/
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

def response (β : ℝ) (κ : SU2 → ℝ) (U : GaugeField (N*2)) :=
  Neutral.weight β κ U - Neutral.second (pairsCount N) * term β κ 0 U

def profile (U : GaugeField (N*2)) :=
  rate (source (opposite N) (fermionLinks U))

lemma regular (hc : IsCutoff κ) (hu : 0 < term β κ 0 U) :
    wilsonWeight β κ U ≠ 0 ∧ (source (opposite N) (fermionLinks U)).coeff 0 ≠ 0 ∧
    0 < ‖gluinoIntegral (opposite N) (fermionLinks U) 0 0‖ := by
  have he := mul_ne_zero_iff.mp hu.ne'
  rw [Neutral.zero_eq β hc,MassBound.marginal] at hu
  exact ⟨he.1,he.2,pos_of_mul_pos_right hu ((wilsonFamily N β hc).nonneg U)⟩

lemma zero_index (hc : IsCutoff κ) (hw : IndexWindow N κ) (hu : 0 < term β κ 0 U) :
    Sector.index U = 0 := by
  by_contra hi
  apply hu.ne'
  apply Complex.ofReal_injective
  rw [← Neutral.zeroth β hc,Neutral.degree_zero hw (Sector.Degree.one 2) hi,Complex.ofReal_zero]

theorem on_vacuum (hc : IsCutoff κ) (hw : IndexWindow N κ) (hu : 0 < term β κ 0 U) :
    0 ≤ profile U ∧ response β κ U = term β κ 0 U * profile U ∧
      4 * profile U = ∑ i, excess (modes (matrix (opposite N) (fermionLinks U)) i) := by
  obtain ⟨h₀,h₁,_⟩ := regular hc hu
  obtain ⟨hp,hs,_⟩ := physical (opposite N) ((wilsonFamily N β hc).regular U h₀) h₁
  refine ⟨hp,?_,hs⟩
  have ht := Neutral.first β hc hw U
  simp only [ScalarMass.term] at ht
  have he : slope (source (opposite N) (fermionLinks U)) = (pairsCount N:ℝ) := by
    rw [slope,div_eq_iff h₁]
    apply mul_left_cancel₀ h₀
    rwa [mul_left_comm (wilsonWeight β κ U)]
  rw [response,Neutral.weight_eq β hc hw,if_pos (zero_index hc hw hu),profile,rate,he,Neutral.second,
    ScalarMass.term,ScalarMass.term]
  field_simp

lemma response_nonneg (β : ℝ) (hc : IsCutoff κ) (hw : IndexWindow N κ)
    (U : GaugeField (N*2)) : 0 ≤ response β κ U := by
  rcases (term_nonneg β hc 0 U).eq_or_lt with he|hp
  · rw [response,← he,mul_zero,sub_zero]
    exact (Neutral.weight_le β hc hw U).1
  rw [(on_vacuum hc hw hp).2.1]
  exact mul_nonneg hp.le (on_vacuum hc hw hp).1

end ChargeLimit.Curvature
