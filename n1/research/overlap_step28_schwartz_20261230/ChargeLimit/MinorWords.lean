import ChargeLimit.MinorFill
import ChargeLimit.MinorPhysical

/-! Pfaffian ratios and uniform absolute bounds for ordered gluino
words of arbitrary length on the original antiperiodic lattice. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Minor
open Contact
variable {N : ℕ+}
open scoped Matrix.Norms.L2Operator

def value (A : FieldOp N) (X : Grassmann N) := berezin (gaussian A * X) / massIntegral N

theorem word_ratio {A : FieldOp N} (ha : Aᵀ = -A) (l : List (Component N)) :
    value A (word l) = pfaffian (pairs N) (fill l A) / pfaffian (pairs N) (C N) := by
  rw [value,fill_exact,orientation (fill_alt l ha)]

theorem word_sq {A : FieldOp N} (ha : Aᵀ = -A) (l : List (Component N)) :
    (value A (word l))^2 = (fill l A).det / (C N).det := by
  rw [value,fill_exact,determinant (fill_alt l ha)]

theorem word_bound {A : FieldOp N} (ha : Aᵀ = -A) (h : ‖A‖ ≤ 1)
    (l : List (Component N)) : ‖value A (word l)‖ ≤ 1 := by
  rw [value,fill_exact]
  exact vacuum_bound (fill_alt l ha) (fill_bound l h)

theorem gluinos (cut : Lattice N) (U : GaugeField N) (hu : Paper.Regular U)
    {m : ℝ} (hm : |m| ≤ 1) (l : List (Component N)) :
    ‖value (C N * massive cut U m) (word l)‖ ≤ 1 := by
  obtain ⟨ha,h⟩ := physical cut U hu hm
  exact word_bound ha h _

theorem massless_words (cut : Lattice N) (U : GaugeField N) (hu : Paper.Regular U)
    (l : List (Component N)) :
    ‖reading cut U (word l)‖ ≤ ‖massIntegral N‖ := by
  obtain ⟨ha,h⟩ := massless_bound cut U hu
  have he := word_bound ha h l
  rwa [value,norm_div,div_le_iff₀ (norm_pos_iff.mpr mass_ne),one_mul] at he

end ChargeLimit.Minor
