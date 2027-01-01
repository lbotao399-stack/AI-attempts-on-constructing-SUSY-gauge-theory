import XuGap.TimeShift

/-!
# Two orders of time smearing

For a compact average followed by a transfer cutoff, either factor
can approach a point. The fixed factor supplies the derivatives
needed for summing all intermediate energy intervals.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {D H : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] {E : EnergyPieces D H}

variable {m : ℕ} {C : ℝ} {T S : TimeField E m C}

def timeBlock (T : TimeField E m C) (f : TimeTest) (j k : ℕ) : H →L[ℂ] H :=
  ∫ t, f t • T.block j k t

variable [CompleteSpace H] {f : TimeTest}

end XuGap
