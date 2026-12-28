import XuGap.ActualShapeInner
import XuGap.EqualTime
noncomputable section
open MeasureTheory Filter Topology
open scoped SchwartzMap
namespace XuGap
variable {H ι L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (X:ContinuumSector S L ι)
 (i:ι) (g:SpaceTest) (hf:HasCompactSupport (⇑g:Momentum→ℂ))
 (y:Spatial) (n:ℕ)
include hf in
theorem actualShapeInner_limit:
    SmoothApprox S.resolution.pieces
      (fun k:ℕ=>actualUnitTimeMap (actualShapeAveragePointForm S (X.fields.form i) g) y
        (timeDilate timeLow (2^(k+firstShell n)))) (actualCompactShapeEnd X i g y):=by
  let f (k:ℕ):TimeTest:=timeDilate timeLow (2^(k+firstShell n))
  let e (k:ℕ):ℝ:=timeMoment (f k)
  have he (k:ℕ):0≤e k:=integral_nonneg fun _=>by positivity
  have ht:Tendsto e atTop (𝓝 0):=(tendsto_add_atTop_iff_nat (firstShell n)).mpr (dyadic_moment timeLow)
  have hM (k:ℕ):Integrable (fun t:ℝ=>‖f k t‖*‖t • axis 0‖):=by
    simp only [norm_smul,time_axis_norm,mul_one,mul_comm ‖f k _‖]
    exact timeMoment_integrable (f k)
  have hm (k:ℕ):∫ t:ℝ,‖f k t‖*‖t • axis 0‖≤e k:=by
    simp only [e,timeMoment,norm_smul,time_axis_norm,mul_one]
    exact le_of_eq (integral_congr_ae (Eventually.of_forall fun t=>mul_comm _ _))
  exact actualShapeSmoothApproxMoment S (actualCompactShapeEnd_regular X i g hf y) _ volume
    (fun t:ℝ=>t • axis 0) (fun k=>f k) e he ht (fun k=>(f k).integrable)
    (fun k=>(timeDilate_mass timeLow (by positivity)).trans timeLow_mass)
    hM hm (fun k v=>actualShapeInner_integrable X i g hf y (f k) v)
    (fun k v=>actualShapeInner_H X i g hf y (f k) v)
#print axioms XuGap.actualShapeInner_limit
end XuGap
