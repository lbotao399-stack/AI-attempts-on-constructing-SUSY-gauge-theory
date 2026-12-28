import XuGap.ActualMeasurementOrbit
import XuGap.CenteredReading
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H) (G : Superalgebra T.resolution.smooth)
variable (g : Grading T.resolution.smooth)
variable {r K E : ℝ} (hr : 0<r) (he : 0<E)
variable (p : EnergyCut (G.P 0) T.cut)
variable (hRep : ∀ z, CutRep T E (G.spinP z) (cutSpinSymbol E z))
variable (A : H→L[ℂ] H)

def actualMeasurement_center (c : ℂ)
    (m : MeasurementOrbit g p he hr 24 K (T.moving A E r)) :
    MeasurementOrbit g p he hr 24 K (T.moving (A-c • 1) E r) where
  center := m.center+c
  localRead := m.localRead
  realize x y := by
    have h := m.realize x y
    rw [JointSpectrum.moving,T.transport_cut] at h ⊢
    rw [map_sub,map_smul,T.transport_unit,compressed,mul_sub,sub_mul,mul_smul_comm,mul_one,smul_mul_assoc,
      T.nested le_rfl,← compressed,h,add_smul]
    abel
  deriv z x := actualMovingNull T G p he hr z hRep _ x

#print axioms XuGap.actualMeasurement_center
end XuGap