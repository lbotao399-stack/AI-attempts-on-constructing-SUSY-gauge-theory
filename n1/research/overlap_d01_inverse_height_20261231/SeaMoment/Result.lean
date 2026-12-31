import SeaMoment.Application
import SeaMoment.Escape

/-! The optimal shared-denominator test and the inverse-square estimate for one registered pair. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMoment

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaEndpoint
variable (r : FixedRegulator) (p : Site r.geometry.n) (i l : Fin 4) (a b : Fin 3)
variable {t : ℝ} (ht : 0 < t) (hu : t ≤ 1)

def liftNorms (E : Set ℝ) : Set ℝ :=
  {v | ∃ φ, onWindow E φ ∧ liftCost r p i l a b ht hu φ = v}

include ht hu

theorem edge_cost {E : Set ℝ} (he : MeasurableSet E) :
    IsGreatest (liftNorms r p i l a b ht hu E) (gapOf r t E) ∧
    gapOf r t E ≤ (SeaZero.volume r t / SeaZero.volume r 0 - 1) * (SeaRatio.ceiling / 2) ∧
    (∀ e : ℝ, Budget r t e →
      (∫ c, (c^2)⁻¹ ∂endpoint r) ≤
        e / (6 * (r.geometry.n:ℝ)^4 * t^2) + 3/2 * SeaRatio.ceiling) := by
  refine ⟨⟨⟨bestGate a b E,bestGate_valid a b he,
    original_exact r p i l a b ht hu he⟩,?_⟩,lift_upper r ht hu he,?_⟩
  · rintro v ⟨φ,hφ,rfl⟩
    exact original_bound r p i l a b ht hu he hφ
  · intro e budget
    simpa only [at_zero,zero_pow (by decide : 2 ≠ 0),sub_zero] using
      full_cost r le_rfl ht hu budget

#print axioms XuGap.SeaMoment.liftNorms
#print axioms XuGap.SeaMoment.edge_cost

end XuGap.SeaMoment
