import ChargeLimit.IRMVT
import ChargeLimit.APReal

/-! Uniform centered Taylor estimate with an arbitrary reference curvature. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Infrared

variable {f f' f'' : ℝ → ℝ} {t C a : ℝ}

lemma even_error (ht : 0 ≤ t) (hc : 0 ≤ C)
    (hf : ∀ v, |v| ≤ t → HasDerivAt f (f' v) v)
    (hg : ∀ v, |v| ≤ t → HasDerivAt f' (f'' v) v)
    (hb : ∀ v, |v| ≤ t → |f'' v - 2*a| ≤ C) :
    |Screening.even f t - a*t^2| ≤ C * t^2 := by
  have hp := abs_le.mp (line_error ht (s:=t) (by rw [abs_of_nonneg ht]) hc hf hg hb)
  have hm := abs_le.mp (line_error ht (s:=-t) (by rw [abs_neg,abs_of_nonneg ht]) hc hf hg hb)
  rw [Screening.even,abs_le]
  constructor <;> linarith

end ChargeLimit.Infrared
