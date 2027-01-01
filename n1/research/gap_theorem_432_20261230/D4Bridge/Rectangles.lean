import XuGap.ActualFiniteBandUltralimit
import XuGap.PhysicalLift

/-!
# Unequal original cuts from a single point form

The common bounding cut is strictly positive even if one or both
rectangle indices vanish. The smaller cut on either side is exact.
-/

noncomputable section

open MeasureTheory Filter Topology Set Metric

open scoped SchwartzMap InnerProductSpace FourierTransform

namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : JointSpectrum H)

    (e : ℕ → ℝ) (A : PointForm S.resolution.pieces)

def fifthArray (l m i : ℕ) : H →L[ℂ] H :=
  (↑((e i)⁻¹ ^ 5) : ℂ) • A.op (S.input (e i*l)) (S.input (e i*m)) 0

theorem fifth_element (l m i : ℕ) (u v : H) :
    ⟪u,fifthArray S e A l m i v⟫_ℂ = (↑((e i)⁻¹ ^ 5) : ℂ) *
      A.read 0 ((S.input (e i*l)).includeBand u) ((S.input (e i*m)).includeBand v) := by
  rw [fifthArray,_root_.smul_apply,inner_smul_right,A.op_element]

end XuGap.NativeSchwartz
