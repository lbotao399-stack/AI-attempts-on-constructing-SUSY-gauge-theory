import XuGap.ActualReadAt
import XuGap.ActualMovingNull
import XuGap.ApartRegions
import XuGap.MeasureOrbit
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : JointSpectrum H) (G : Superalgebra T.resolution.smooth)
variable (g : Grading T.resolution.smooth)
variable (hMomentum : ∀ x v, G.P 0 (T.translate x v)=T.translate x (G.P 0 v))
variable (hEnergy : ∀ x v, G.shiftEnergy (T.translate x v)=T.translate x (G.shiftEnergy v))
variable (hGrade : ∀ x v, g.core (T.translate x v)=T.translate x (g.core v))
variable (hSpin : ∀ x z v, G.spin z (T.translate x v)=T.translate x (G.spin z v))
variable {r K E : ℝ} (hr : 0 < r) (A : LocalReading G g r K)
variable (hRemote : ∀ z x y, apart (closedBall x (4*r)) (closedBall y (4*r)) →
  WardPair (actualReadAt T G g hMomentum hEnergy hGrade A x)
    (actualReadAt T G g hMomentum hEnergy hGrade A y) z)
def actualReadingFamily (x : Momentum) : ReadingFamily G g r 24 K where
  read y := actualReadAt T G g hMomentum hEnergy hGrade A (r • (x+spaceVector y))
  localWard z _ _ hv := hRemote z _ _ (apart_translates hr x hv)
  strong z u := (actualVariationCont T G g hMomentum hEnergy hGrade A hSpin z u).comp
    (continuous_const.smul (continuous_const.add spaceVector.continuous))

def actualMeasurementOrbit (p : EnergyCut (G.P 0) T.cut) (he : 0 < E)
    (hRep : ∀ z, CutRep T E (G.spinP z) (cutSpinSymbol E z)) :
    MeasurementOrbit g p he hr 24 K (T.moving A.op E r) where
  center := 0
  localRead := actualReadingFamily T G g hMomentum hEnergy hGrade hSpin hr A hRemote
  realize x y := by
    rw [JointSpectrum.moving,T.transport_cut,zero_smul,sub_zero]
    rfl
  deriv z x := actualMovingNull T G p he hr z hRep A.op x

#print axioms XuGap.actualReadingFamily
#print axioms XuGap.actualMeasurementOrbit
end XuGap
