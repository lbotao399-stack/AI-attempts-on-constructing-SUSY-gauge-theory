import LocalBounds.EvenProfile
import LocalBounds.PrimitiveVector
/-! The two coefficients of the mixed rows form a spinor on the
undotted null line precisely by the transverse probe identities. -/
noncomputable section
open MeasureTheory Set Topology Filter
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 900000

variable {L : Finset UniformGradient.Chart}

def Compose.transverseRow (z : Z) (w : Momentum) : Z :=
  (det z (firstRow (coordinates w)),det z (secondRow (coordinates w)))

theorem Compose.transverse_det (z : Z) (w : Momentum) (hw : w 0 = 0) :
    det (bar z) (transverseRow z w) = -(ray z w)/2 := by
  have h (i : Fin 4) : coordinates w i = w i := rfl
  simp only [transverseRow,firstRow,secondRow,h,hw,det,bar,ray,symbol,Complex.ofReal_zero]
  ring

theorem Compose.bar_frame (z : Z) :
    det (bar z) (perp (bar z)) = det z (perp z) := by
  simp [bar,det,perp]
  ring

theorem Compose.transverse_aligned (p : Probe L) :
    ∃ c : ℂ,
      det p.spinor (firstRow (coordinates p.w)) = c * conj p.spinor.1 ∧
      det p.spinor (secondRow (coordinates p.w)) = c * conj p.spinor.2 := by
  have f : det (bar p.spinor) (perp (bar p.spinor)) = 1 :=
    (bar_frame p.spinor).trans (companion p)
  obtain ⟨h,k⟩ := frame_row f (transverseRow p.spinor p.w)
  rw [transverse_det p.spinor p.w p.spatial,p.normalized.2.1,neg_zero,zero_div,zero_mul,add_zero] at h k
  exact ⟨_,h.symm,k.symm⟩

#print axioms XuGap.Compose.transverse_det
#print axioms XuGap.Compose.bar_frame
#print axioms XuGap.Compose.transverse_aligned
end XuGap
