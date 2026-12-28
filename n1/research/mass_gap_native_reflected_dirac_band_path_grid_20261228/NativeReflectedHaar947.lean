import XuGap.NativeReflectedBandVector947
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Measure.Haar.Unique
namespace XuGap.NativeReflectedHaar947
noncomputable section
open MeasureTheory UnitAddTorus
open XuGap.NativeSmoothBandRealDenom947 XuGap.NativeReflectedBandVector947
open scoped BigOperators
abbrev Torus:=UnitAddTorus (Fin 4)

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume:Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def torR (x:Torus):Torus:=fun i=>if i=2 then -x i else x i

def torREquiv:Torus≃ᵐTorus:=
  MeasurableEquiv.piCongrRight (fun i=>if i=2 then MeasurableEquiv.neg UnitAddCircle else MeasurableEquiv.refl UnitAddCircle)

theorem torREquiv_apply (x:Torus):torREquiv x=torR x:=by
  funext i
  by_cases h:i=2 <;> simp [torREquiv,torR,h,MeasurableEquiv.piCongrRight]

theorem torR_preserving:MeasurePreserving torR (volume:Measure Torus) volume:=by
  change MeasurePreserving (fun (x:Torus) i=>if i=2 then -(x i) else x i)
    (Measure.pi (fun _:Fin 4=>AddCircle.haarAddCircle)) (Measure.pi (fun _:Fin 4=>AddCircle.haarAddCircle))
  apply measurePreserving_pi (fun _:Fin 4=>AddCircle.haarAddCircle) (fun _:Fin 4=>AddCircle.haarAddCircle)
    (f:=fun i z=>if i=2 then -z else z)
  intro i
  by_cases h:i=2
  · simpa only [h,if_true] using Measure.measurePreserving_neg AddCircle.haarAddCircle
  · simpa only [h,if_false] using MeasurePreserving.id AddCircle.haarAddCircle

theorem mFourier_reflect_argument (r:Alias) (x:Torus):
    mFourier r (torR x)=mFourier (reflAlias r) x:=by
  simp only [mFourier,ContinuousMap.coe_mk]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h:i=2 <;> simp [torR,reflAlias,h,fourier_apply,smul_neg,neg_smul]

/-- Exact single-axis reflection of the actual normalized Fourier
coefficient. Applies to each genuine native spin matrix entry;
the spin Pin intertwiner is constant and outside the integral. -/
theorem coeff_reflect (f:Torus→ℂ) (r:Alias):
    mFourierCoeff (fun x=>f (torR x)) r=mFourierCoeff f (reflAlias r):=by
  unfold mFourierCoeff
  have hrneg:reflAlias (-r)= -reflAlias r:=by funext i;by_cases h:i=2 <;> simp [reflAlias,h]
  have he:MeasurableEmbedding torR:=by
    simpa only [show (torREquiv:Torus→Torus)=torR from funext torREquiv_apply] using torREquiv.measurableEmbedding
  rw [←torR_preserving.integral_comp he (fun x:Torus=>mFourier (-reflAlias r) x • f x)]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [mFourier_reflect_argument,←hrneg,reflAlias_involution]

end
end XuGap.NativeReflectedHaar947
#print axioms XuGap.NativeReflectedHaar947.torREquiv_apply
#print axioms XuGap.NativeReflectedHaar947.torR_preserving
#print axioms XuGap.NativeReflectedHaar947.mFourier_reflect_argument
#print axioms XuGap.NativeReflectedHaar947.coeff_reflect
