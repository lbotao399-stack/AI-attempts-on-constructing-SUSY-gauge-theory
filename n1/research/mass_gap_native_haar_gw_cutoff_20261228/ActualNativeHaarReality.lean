import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Measure.Haar.Unique
namespace XuGap.ActualNativeHaarReality
noncomputable section
open MeasureTheory UnitAddTorus
open scoped BigOperators ComplexConjugate
abbrev Torus:=UnitAddTorus (Fin 4)
abbrev Index:=Fin 4→ℤ

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume:Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem coeff_conj (f:Torus→ℂ) (n:Index):
    mFourierCoeff (fun x=>star (f x)) n=star (mFourierCoeff f (-n)):=by
  unfold mFourierCoeff
  change (∫ t:Torus,mFourier (-n) t • conj (f t))=
    conj (∫ t:Torus,mFourier (-(-n)) t • f t)
  rw [←integral_conj]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [neg_neg,smul_eq_mul,starRingEnd_apply,star_mul]
  rw [mFourier_neg]
  exact mul_comm _ _

theorem mFourier_neg_argument (n:Index) (x:Torus):
    mFourier n (-x)=mFourier (-n) x:=by
  simp only [mFourier,ContinuousMap.coe_mk]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Pi.neg_apply,fourier_apply,smul_neg,neg_smul]

theorem coeff_neg_argument (f:Torus→ℂ) (n:Index):
    mFourierCoeff (fun x=>f (-x)) n=mFourierCoeff f (-n):=by
  unfold mFourierCoeff
  simp only [neg_neg]
  have hm:MeasurePreserving (fun x:Torus=>-x) (volume:Measure Torus) volume:=by
    change MeasurePreserving (fun (x:Torus) i=>-(x i)) (Measure.pi (fun _:Fin 4=>AddCircle.haarAddCircle)) (Measure.pi (fun _:Fin 4=>AddCircle.haarAddCircle))
    exact measurePreserving_pi _ _ (fun i=>Measure.measurePreserving_neg AddCircle.haarAddCircle)
  have hneg:MeasurableEmbedding (fun x:Torus=>-x):=(MeasurableEquiv.neg Torus).measurableEmbedding
  rw [←hm.integral_comp hneg (fun x:Torus=>mFourier n x • f x)]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [mFourier_neg_argument]

/-- If the original periodic component obeys the physical spin
reality with index reversal, each actual position coefficient obeys
the corresponding real relation; no momentum mesh assumed. -/
theorem coeff_reality (f g:Torus→ℂ) (ε:ℝ)
    (h:∀ x,f x=(ε:ℂ)*star (g (-x))) (n:Index):
    mFourierCoeff f n=(ε:ℂ)*star (mFourierCoeff g n):=by
  have he:f=fun x=>(ε:ℂ)*star (g (-x)):=funext h
  rw [he]
  have h1:mFourierCoeff (fun x:Torus=>(ε:ℂ)*star (g (-x))) n=
      (ε:ℂ)*mFourierCoeff (fun x=>star (g (-x))) n:=by
    unfold mFourierCoeff
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [smul_eq_mul]
    ring
  rw [h1,coeff_conj,coeff_neg_argument,neg_neg]

#print axioms XuGap.ActualNativeHaarReality.coeff_conj
#print axioms XuGap.ActualNativeHaarReality.mFourier_neg_argument
#print axioms XuGap.ActualNativeHaarReality.coeff_neg_argument
#print axioms XuGap.ActualNativeHaarReality.coeff_reality
end
end XuGap.ActualNativeHaarReality
