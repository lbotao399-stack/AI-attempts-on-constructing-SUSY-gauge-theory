import ActualOldOrdinaryOriginalBlockMass432
import ActualOldOrdinaryOriginalReserveCompose432
import ActualOldOrdinaryOriginalPathEndpointSupport432
import ActualOldOrdinaryOriginalGroupedProductBall432
/-! One exact literal grouped product occurrence. Complete group
before taking colors absolute; actual canonical transport weight and
quadratic same-lift sorting moment use separate genuine spare rates.
A zero constituent stays in its original path roster. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeFaceSelectorBall851
open XuGap.ActualReplicaPlaquette851 XuGap.ActualU1GaugeAdmissionU01
open scoped Matrix BigOperators ENNReal
set_option maxHeartbeats 1700000
variable {I J K Read:Type}
variable {N:ℕ}[NeZero N]

theorem actualOldOrdinaryOriginalFlatScalarBlockCap432(B:ActualColorBlock)(b:ℂ)(h:B=b•(1:ActualColorBlock)):
    ‖b‖≤actualOldOrdinaryOriginalBlockNorm432 B:=by
  have hh:=actualOldOrdinaryOriginalBlockEntryLe432 B 0 0
  rw [h] at hh
  rw [h]
  simpa using hh

-- The real pathwise inequality is expressed before ENNReal. The
-- variables X,Y are actual grouped block norms; A0,B0 the same
-- physical flat block norms; B the true raw B block norm.
theorem actualOldOrdinaryOriginalGroupedProductScalarPrice432(a x y w t X Y A0 B0 B T D u:ℝ)
    (ha:0<a)(hx:0≤x)(hy:0≤y)(hw:0≤w)(ht:0≤t)
    (hX:0≤X)(hY:0≤Y)(hA0:0≤A0)(hB0:0≤B0)(hB:0≤B)(hT:0≤T)(hD:0≤D)
    (hu:0≤u)(hLen:D≤3*(x+y))(hExp:u≤Real.exp (a*(x+y))):
    (3*X*B+3*A0*Y+4*T*D^2*A0*B0)*(w*t*u)≤
      3*(X*(w*Real.exp (a*x)))*(B*(t*Real.exp (a*y)))+
      3*(A0*(w*Real.exp (a*x)))*(Y*(t*Real.exp (a*y)))+
      (4*T*(6/a)^2)*(A0*(w*Real.exp (2*a*x)))*(B0*(t*Real.exp (2*a*y))):=by
  have hE:Real.exp (a*(x+y))=Real.exp (a*x)*Real.exp (a*y):=by rw [mul_add,Real.exp_add]
  have hM:D^2*u≤(6/a)^2*Real.exp (2*a*x)*Real.exp (2*a*y):=by
    refine (mul_le_mul (pow_le_pow_left₀ hD hLen 2) hExp hu (by positivity)).trans ?_
    exact actualOldOrdinaryOriginalGroupedProductMoment432 a x y ha hx hy
  rw [add_mul,add_mul]
  apply add_le_add
  · apply add_le_add
    · calc
        _≤(3*X*B)*(w*t*Real.exp (a*(x+y))):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hExp (by positivity)) (by positivity)
        _=_:=by rw [hE];ring
    · calc
        _≤(3*A0*Y)*(w*t*Real.exp (a*(x+y))):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hExp (by positivity)) (by positivity)
        _=_:=by rw [hE];ring
  · calc
      _=(4*T*A0*B0*w*t)*(D^2*u):=by ring
      _≤(4*T*A0*B0*w*t)*((6/a)^2*Real.exp (2*a*x)*Real.exp (2*a*y)):=mul_le_mul_of_nonneg_left hM (by positivity)
      _=_:=by ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalFlatScalarBlockCap432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalGroupedProductScalarPrice432
