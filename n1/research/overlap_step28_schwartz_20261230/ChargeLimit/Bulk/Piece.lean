import ChargeLimit.Bulk.Mean
import ChargeLimit.MinorSmear
import ChargeLimit.WardLetter

/-! Cut the observable on any measurable field set while keeping the complete original denominator. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Minor (fermionic bosonic loss)
open Force (action faces)
variable {N : ℕ+} {β r t d A B K C z a b q : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)}
open ChargeLimit.Finite Ordered
open Contact (weighted)
open scoped SchwartzMap
variable {k : ℕ} {O : GaugeField (N*2) → Grassmann N}

def piece (β : ℝ) (c : SU2 → ℝ) (s : Set (GaugeField (N*2)))
    (O : GaugeField (N*2) → Grassmann N) :=
  ((∫ U in s, weighted β c O U ∂gaugeMeasure (N*2)) / massIntegral N) /
    (fermionic N β c : ℂ)

lemma split (β : ℝ) (hc : IsCutoff c) {s : Set (GaugeField (N*2))}
    (hs : MeasurableSet s) (hi : Integrable (weighted β c O) (gaugeMeasure (N*2))) :
    expectation β c O - piece β c sᶜ O = piece β c s O := by
  rw [sub_eq_iff_eq_add,Paper.expectation,Contact.vacuum_eq N β hc]
  change (∫ U, weighted β c O U ∂gaugeMeasure (N*2)) /
    ((fermionic N β c : ℂ) * massIntegral N) = _
  rw [piece,piece,← add_div,← add_div,integral_add_compl hs hi,
    mul_comm (↑(fermionic _ _ _) : ℂ),div_div]

lemma piece_le (β : ℝ) (hc : IsCutoff c) (s : Set (GaugeField (N*2)))
    (h : ∀ U, wilsonWeight β c U ≠ 0 → Minor.Cover (O U) b) :
    ‖piece β c s O‖ ≤
      ((∫ U in s, wilsonWeight β c U ∂gaugeMeasure (N*2)) * b) / fermionic N β c := by
  have hp := (Minor.comparison N β hc).1
  rw [piece,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
    ← integral_div,← integral_mul_const]
  exact div_le_div_of_nonneg_right (norm_integral_le_of_norm_le
    ((Minor.pure_integrable N β hc).integrableOn.mul_const b)
    (Eventually.of_forall (Minor.pointwise hc h))) hp.le

end ChargeLimit.Bulk
