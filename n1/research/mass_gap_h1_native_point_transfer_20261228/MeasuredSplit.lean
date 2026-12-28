import D4Bridge.RealIndices
import XuGap.PhysicalQuadratic

/-! The measurement identity and the Ward action are unchanged by fixing
symmetric labels. Only the last, self-adjoint use of the split needs this choice. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι}

def measuredStress {i : TripleIndex → ι} (W : StressSystem Z.fields i) :
    StressSystem (measuredSector Z).fields i where
  T := W.T
  J := W.J
  c := W.c
  conserve := W.conserve
  localT := W.localT
  localJ := W.localJ
  exchange := W.exchange
  last := W.last
  identity := W.identity
  ordinary := W.ordinary

theorem gap_of_measured_split (i : TripleIndex → ι)
    (W : StressSystem Z.fields i) (hi : ∀ p, realReading Z (i p))
    (h : Z.smallTensor i) {e₀ : ℝ} (he₀ : 0 < e₀) (h0 : e₀ ≤ 1)
    (split : Z.transferSplit i e₀) :
    ∃ e : ℝ, 0 < e ∧ J.HP e = 0 ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ q ∈ jointSupport J.μ, q = 0 ∨ e^2 ≤ q.1^2 - ‖q.2‖^2 := by
  have fixed (p : TripleIndex) : (measuredSector Z).fields.conjugate (i p) = i p := by
    change measuredDual Z (i p) = _
    exact if_pos (hi p)
  exact (measuredSector Z).gap_of_split i (measuredStress W) fixed h he₀ h0 split

#print axioms XuGap.NativeSchwartz.measuredStress
#print axioms XuGap.NativeSchwartz.gap_of_measured_split
end XuGap.NativeSchwartz
