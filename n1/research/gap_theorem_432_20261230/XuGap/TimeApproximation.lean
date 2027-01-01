import XuGap.SmoothApproximation
import XuGap.TimeRegularization

/-!
# Removing either time average on the common smooth domain

The factor kept fixed supplies all Schwartz seminorms. Only the first
absolute moment of the other test enters the error.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {D H : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {E : EnergyPieces D H}

variable {m : ℕ} {C : ℝ} {T S : TimeField E m C}

variable [CompleteSpace H]

theorem TimeField.smear_bound (T : TimeField E m C) (f : TimeTest) :
    SmoothBound E (T.smear f) := by
  intro r
  exact ⟨r+m+2,_,mul_nonneg (unitCost_nonneg r m T.nonneg)
    (apply_nonneg (blockTest volume (1:ℝ) (r+m+2)) f),T.energy r f⟩

end XuGap
