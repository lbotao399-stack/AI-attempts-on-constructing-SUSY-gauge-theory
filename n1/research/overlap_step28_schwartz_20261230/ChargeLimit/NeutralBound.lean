import ChargeLimit.NeutralEnvelope

/-! Every degree-two insertion with a one-pair price can be bounded
using only the retained scalar coefficient. -/
noncomputable section
open Paper
open scoped Matrix
namespace ChargeLimit.Neutral
open ScalarMass (scalar moment pairsCount)
open Center (undo convertRaw delta)
open Contact (C weighted)
open Finite (IndexWindow MatrixZ letters)
open Sector (Homogeneous charge Degree)
variable {N : ℕ+} {j : ℕ} {X Y : Grassmann N} {p q : Component N}
  {β : ℝ} {κ : SU2 → ℝ} {U : GaugeField (N*2)} {u v : Bool}

open ScalarMass (term)
open Sector (index)

open MeasureTheory Filter
open Minor (fermionic)
open ScalarMass (term_nonneg term_integrable)

open ScalarMass (Priced)
variable {b : ℝ} {O : GaugeField (N*2) → Grassmann N}

lemma pointwise (hc : IsCutoff κ) (hw : IndexWindow N κ) (hb : 0 ≤ b)
    (hp : ∀ U, wilsonWeight β κ U ≠ 0 → Priced 1 (O U) b)
    (hd : ∀ U, Degree 2 (O U)) (U : GaugeField (N*2)) :
    ‖weighted β κ O U / massIntegral N‖ ≤ envelope β κ U * b := by
  by_cases hi : index U = 0
  · rw [same_envelope β hc hw hi]
    exact ScalarMass.pointwise hc hb hp U
  change ‖density β κ U (O U)‖ ≤ _
  rw [degree_zero hw (hd U) hi,norm_zero]
  exact mul_nonneg (envelope_nonneg β hc hw U) hb

theorem numerator (hc : IsCutoff κ) (hw : IndexWindow N κ) (hb : 0 ≤ b)
    (hp : ∀ U, wilsonWeight β κ U ≠ 0 → Priced 1 (O U) b)
    (hd : ∀ U, Degree 2 (O U)) :
    ‖latticeIntegral β κ O / massIntegral N‖ ≤
      (∫ U, envelope β κ U ∂gaugeMeasure (N*2)) * b := by
  change ‖(∫ U, weighted β κ O U ∂gaugeMeasure (N*2)) / massIntegral N‖ ≤ _
  rw [← integral_div,← integral_mul_const]
  exact norm_integral_le_of_norm_le ((finite N β hc).mul_const b)
    (Eventually.of_forall (pointwise hc hw hb hp hd))

theorem normalized (hc : IsCutoff κ) (hw : IndexWindow N κ) (hb : 0 ≤ b)
    (hp : ∀ U, wilsonWeight β κ U ≠ 0 → Priced 1 (O U) b)
    (hd : ∀ U, Degree 2 (O U)) :
    ‖expectation β κ O‖ ≤ cost N β κ * b := by
  have h := (Minor.comparison N β hc).1
  rw [expectation,Contact.vacuum_eq N β hc]
  change ‖latticeIntegral β κ O / ((fermionic N β κ : ℂ) * massIntegral N)‖ ≤ _
  rw [mul_comm (↑(fermionic N β κ) : ℂ),← div_div,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos h,← integrate β hc hw,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (numerator hc hw hb hp hd) h.le

end ChargeLimit.Neutral
