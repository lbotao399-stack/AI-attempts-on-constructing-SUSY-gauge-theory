import ChargeLimit.ScalarNormalized
import ChargeLimit.MassPrices

/-! At fixed order the external price can be taken at one.
Only the first k+2 signed scalar readings are needed, at any sites. -/
noncomputable section
open Paper Polynomial
namespace ChargeLimit.ScalarMass
variable {p g h : ℝ[X]} {x y z : ℝ} {q j : ℕ}

variable {N : ℕ+} {A : FieldOp N} {cut : Lattice N} {V : GaugeField N}

open MeasureTheory Filter
open Contact (weighted)
open Minor (fermionic)
open Finite (MatrixZ letters)
variable {β b : ℝ} {κ : SU2 → ℝ} {U : GaugeField (N*2)} {k : ℕ}
  {O : GaugeField (N*2) → Grassmann N}

lemma price_le (Z : MatrixZ) (l : Fin k → Paper.Field) {t : ℝ}
    (ht : t ∈ Set.Ioc (0:ℝ) 1) :
    MassBound.bill t⁻¹ Z l ≤ ((t⁻¹)^2)^k * Minor.total Z l := by
  rw [← MassBound.bill_one]
  exact MassBound.bill_le (inv_pos.mpr ht.1).le
    (one_le_inv₀ ht.1 |>.mpr ht.2) zero_le_one (le_of_eq (mul_one _).symm) Z l

theorem words (hc : IsCutoff κ) (hu : wilsonWeight β κ U ≠ 0) (Z : MatrixZ)
    (l : Fin k → Paper.Field) (y : Fin k → Lattice N) :
    Priced k (letters Z l y U) (Minor.total Z l) :=
  fun _ ht => (MassBound.words (inv_pos.mpr ht.1).le hc hu Z l y).mono (price_le Z l ht)

theorem labels (β : ℝ) (hc : IsCutoff κ) (Z : MatrixZ)
    (l : Fin k → Paper.Field) (y : Fin k → Lattice N) :
    ‖expectation β κ (letters Z l y)‖ ≤ cost N β κ k * Minor.total Z l :=
  normalized hc (Minor.total_nonneg Z l) (fun _ hu => words hc hu Z l y)

end ChargeLimit.ScalarMass
