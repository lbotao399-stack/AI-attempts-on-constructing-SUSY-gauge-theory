import XuGap.ActualUnitTimeFieldSpectral
import XuGap.ActualUnitTimeLinear
noncomputable section
open MeasureTheory
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (F:PointForm S.resolution.pieces)
 (hT:∀ x y u v,F.read (x+y) (S.translate y u) (S.translate y v)=F.read x u v)
 (y:Spatial) {K:ℝ} {d:ℕ} (hK:0≤K)
 (hPoly:∀ e:ℝ,0≤e→∀ x:Momentum,‖physicalPoint F e x‖≤K*(1+e)^d)
def actualUnitTimeField_constructed:TimeField S.resolution.pieces d (K*3^d):=
  actualUnitTimeField F y hT hK hPoly (actualUnitTimeLinear F hT y)
    (actualUnitTimeMap_matrix F hT y) (actualUnitTimeMap_regular F y)
set_option maxHeartbeats 800000 in
theorem actualUnitTimeField_constructed_spectral:
    (actualUnitTimeField_constructed F hT y hK hPoly).Spectral:=
  actualUnitTimeField_spectral S F y hK hPoly hT (actualUnitTimeLinear F hT y)
    (actualUnitTimeMap_matrix F hT y) (actualUnitTimeMap_regular F y)
#print axioms XuGap.actualUnitTimeField_constructed
#print axioms XuGap.actualUnitTimeField_constructed_spectral
end XuGap
