import XuGap.ActualNativeHaarReality
import XuGap.ActualStationaryReflectedBandWidth948

/-! Haar torus coefficient reflection of third axis only, same
actual original coefficient labels and no discrete mesh. -/
noncomputable section
namespace XuGap.ActualStationaryReflectedFourier948
open MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate
open XuGap.ActualStationaryReflectedBandWidth948
abbrev Torus:=UnitAddTorus (Fin 4)
abbrev Index:=Fin 4→ℤ

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume:Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def turnCoordinate (i:Fin 4):UnitAddCircle≃ᵐ UnitAddCircle:=
  if i=2 then MeasurableEquiv.neg UnitAddCircle else MeasurableEquiv.refl _
def turnTorus : Torus≃ᵐ Torus:=MeasurableEquiv.piCongrRight turnCoordinate

theorem turnTorus_apply (x:Torus) (i:Fin 4):
    turnTorus x i=if i=2 then -x i else x i:=by
  change turnCoordinate i (x i)=_
  by_cases hi:i=2 <;> simp [turnTorus,turnCoordinate,hi]

theorem turnTorus_preserving:MeasurePreserving turnTorus (volume:Measure Torus) volume:=by
  have hm:MeasurePreserving (fun (x:Torus) i=>turnCoordinate i (x i))
      (Measure.pi (fun _:Fin 4=>AddCircle.haarAddCircle)) (Measure.pi (fun _:Fin 4=>AddCircle.haarAddCircle)):=by
    apply measurePreserving_pi
    intro i
    by_cases hi:i=2
    · simpa [turnCoordinate,hi] using Measure.measurePreserving_neg AddCircle.haarAddCircle
    · simpa [turnCoordinate,hi] using (MeasurePreserving.id (μ:=AddCircle.haarAddCircle))
  exact hm

theorem mFourier_turn (n:Index) (x:Torus):
    mFourier n (turnTorus x)=mFourier (turnA n) x:=by
  simp only [mFourier,ContinuousMap.coe_mk]
  apply Finset.prod_congr rfl
  intro i _
  rw [turnTorus_apply]
  by_cases hi:i=2 <;> simp [turnA,hi,fourier_apply,smul_neg,neg_smul]

theorem coeff_turn (f:Torus→ℂ) (n:Index):
    mFourierCoeff (fun x=>f (turnTorus x)) n=mFourierCoeff f (turnA n):=by
  unfold mFourierCoeff
  rw [←turnTorus_preserving.integral_comp turnTorus.measurableEmbedding
    (fun x:Torus=>mFourier (-(turnA n)) x • f x)]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [mFourier_turn]
  have he:turnA (-(turnA n))=-n:=by
    funext i
    by_cases hi:i=2 <;> simp [turnA,hi]
  rw [he]

end XuGap.ActualStationaryReflectedFourier948
end
#print axioms XuGap.ActualStationaryReflectedFourier948.turnTorus_apply
#print axioms XuGap.ActualStationaryReflectedFourier948.turnTorus_preserving
#print axioms XuGap.ActualStationaryReflectedFourier948.mFourier_turn
#print axioms XuGap.ActualStationaryReflectedFourier948.coeff_turn
