import XuGap.LorentzSupport
import XuGap.TimeWindow

noncomputable section

open MeasureTheory Set

open scoped FourierTransform SchwartzMap ContDiff ENat InnerProductSpace

namespace XuGap

def actualLineFrequency (v : Momentum) : Momentum →L[ℝ] ℝ :=
  (innerSL ℝ v)

end XuGap
