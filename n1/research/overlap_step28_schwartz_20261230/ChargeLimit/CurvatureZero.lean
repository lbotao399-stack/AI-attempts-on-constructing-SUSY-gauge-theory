import ChargeLimit.NeutralPressure
import ChargeLimit.ScalarMinor

/-! At a zero of the vacuum the undivided numerator vanishes for one
pair. For two pairs its residue is bounded by the full second coefficient. -/
noncomputable section
open Paper MeasureTheory Filter
namespace ChargeLimit.Curvature
open ScalarMass (term source matrix pairsCount Priced term_nonneg term_integrable)
open Neutral (reading second)
open Contact (weighted)
open Finite (IndexWindow)
open Minor (fermionic)
variable {N : ℕ+} {β b : ℝ} {κ : SU2 → ℝ} {U : GaugeField (N*2)} {j : ℕ}
  {O : GaugeField (N*2) → Grassmann N}

lemma singular {p : Polynomial ℝ} (hp : ScalarMass.Positive p)
    (h₀ : p.coeff 0 = 0) (h₁ : p.coeff 1 = 0) {v : ℝ} (hb : 0 ≤ b)
    (he : ∀ z ∈ Set.Ioc (0:ℝ) 1, z^j * v ≤ p.eval z * b) :
    (j = 1 → v ≤ 0) ∧ (j = 2 → v ≤ p.coeff 2 * b) := by
  constructor
  · rintro rfl
    apply Neutral.drop_tail (s:=p.eval 1 * b)
    intro z hz
    have h := (he z hz).trans (mul_le_mul_of_nonneg_right (hp.tail hz.1.le hz.2 2) hb)
    simp only [ScalarMass.low,Finset.sum_range_succ,Finset.sum_range_zero,h₀,h₁,
      zero_mul,zero_add,pow_one] at h
    apply le_of_mul_le_mul_left _ hz.1
    linarith only [h]
  rintro rfl
  apply Neutral.drop_tail (s:=p.eval 1 * b)
  intro z hz
  have h := (he z hz).trans (mul_le_mul_of_nonneg_right (hp.tail hz.1.le hz.2 3) hb)
  simp only [ScalarMass.low,Finset.sum_range_succ,Finset.sum_range_zero,h₀,h₁,
    zero_mul,zero_add] at h
  apply le_of_mul_le_mul_left _ (pow_pos hz.1 2)
  linarith only [h]

theorem zero (hc : IsCutoff κ) (hw : IndexWindow N κ) (hb : 0 ≤ b)
    (hp : ∀ U, wilsonWeight β κ U ≠ 0 → Priced j (O U) b) (hu : term β κ 0 U = 0) :
    (j = 1 → ‖weighted β κ O U / massIntegral N‖ ≤ 0) ∧
    (j = 2 → ‖weighted β κ O U / massIntegral N‖ ≤ term β κ 2 U * b) := by
  by_cases h : wilsonWeight β κ U = 0
  · simp [weighted,ScalarMass.term,h]
  have hv := (wilsonFamily N β hc).regular U h
  have hn : 0 ≤ wilsonWeight β κ U := (wilsonFamily N β hc).nonneg U
  have hz := Neutral.first β hc hw U
  rw [hu,mul_zero] at hz
  rw [ScalarMass.term] at hz hu
  have he := singular (ScalarMass.balanced (opposite N) hv).pos
    ((mul_eq_zero.mp hu).resolve_left h) ((mul_eq_zero.mp hz).resolve_left h) hb
    (fun _ hz' => ScalarMass.power_bound (opposite N) hv hb (hp U h) hz')
  rw [weighted,mul_div_assoc,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn,
    ScalarMass.term,mul_assoc]
  exact ⟨fun e => mul_nonpos_of_nonneg_of_nonpos hn (he.1 e),
    fun e => mul_le_mul_of_nonneg_left (he.2 e) hn⟩

end ChargeLimit.Curvature
