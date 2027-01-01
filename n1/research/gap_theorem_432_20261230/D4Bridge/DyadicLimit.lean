import XuGap.ActualFiniteBandUltralimit
import XuGap.PhysicalLift

/-!
# From selected ultralimits to ordinary small energies

It suffices to obtain one ultralimit on each strictly increasing
selection of dyadic indices. A surviving lower bound would survive
every further selection. Passing to intermediate energies costs 32
by nesting the two outside cuts.
-/

noncomputable section

open MeasureTheory Filter Topology Set Metric

open scoped SchwartzMap InnerProductSpace FourierTransform

namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}

def dyadicEnergy (n : ℕ) : ℝ := (1/2 : ℝ)^n

theorem dyadic_pos (n : ℕ) : 0 < dyadicEnergy n := by
  unfold dyadicEnergy
  positivity

theorem dyadic_le_one (n : ℕ) : dyadicEnergy n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

end XuGap.NativeSchwartz
