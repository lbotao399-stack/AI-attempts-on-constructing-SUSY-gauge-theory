import ActualOldFrameExpGroupCore432
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import ActualOldNativeInstalledOwnerProfile432
/-! Native coordinate side of exact #2155 Pauli-Haar bridge.
The old stored compact chart has the SAME q-vector order as the
archive's physicalVectorPart (Im U01, Re U01, Im U00), with no
scale or sign change. Haar measure equivalence itself is a
distinct original ownerSourceHaarPreserving/source theorem. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualRepairCompactAngle851
open scoped Matrix BigOperators
noncomputable section
def actualOldNativePauliRadius432(v:Fin 3→ℝ):ℝ:=Real.sqrt (∑c,v c^2)
def actualOldNativePauliVector432(U:SU2):Fin 3→ℝ:=
  ![(fundamental U 0 1).im,(fundamental U 0 1).re,(fundamental U 0 0).im]
def actualOldNativePauliDensity432(v:Fin 3→ℝ):ℝ:=
    (Real.sinc (actualOldNativePauliRadius432 v))^2/(2*Real.pi^2)
theorem actualOldNativeFrameSincEq432(v:Fin 3→ℝ):
    actualFrameSincSeries (∑a,v a^2)=Real.sinc (actualOldNativePauliRadius432 v):=by
  have hs:0≤∑a,v a^2:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  let r:=actualOldNativePauliRadius432 v
  have hr:r^2=∑a,v a^2:=Real.sq_sqrt hs
  change actualFrameSincSeries (∑a,v a^2)=Real.sinc r
  rw [←hr]
  by_cases hz:r=0
  · rw [hz,zero_pow (by norm_num:2≠0),actualFrameSincZero,Real.sinc_zero]
  · rw [actualFrameSincSquareEval _ hz,Real.sinc_of_ne_zero hz]
theorem actualOldNativeFrameVectorPart432(v:Fin 3→ℝ):
    actualOldNativePauliVector432 (actualFrameExpGroup v)=
      (fun c=>Real.sinc (actualOldNativePauliRadius432 v)*v c):=by
  unfold actualOldNativePauliVector432
  rw [actualFrameExpGroupMatrix,actualFrameExpQuat,actualOldNativeFrameSincEq432]
  funext c
  fin_cases c <;> simp [quat,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
theorem actualOldNativeFrameRealPart432(v:Fin 3→ℝ):
    (fundamental (actualFrameExpGroup v) 0 0).re=Real.cos (actualOldNativePauliRadius432 v):=by
  have hs:0≤∑a,v a^2:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hr:actualOldNativePauliRadius432 v^2=∑a,v a^2:=Real.sq_sqrt hs
  rw [actualFrameExpGroupMatrix,actualFrameExpQuat,←hr,actualFrameCosSquareEval]
  simp [quat,Complex.add_re,Complex.mul_re]
  rw [←Complex.ofReal_cos,Complex.ofReal_re]
theorem actualOldNativeFramePositiveHemisphere432(v:Fin 3→ℝ)
    (h:actualOldNativePauliRadius432 v<Real.pi/2):
    0<(fundamental (actualFrameExpGroup v) 0 0).re:=by
  rw [actualOldNativeFrameRealPart432]
  have hn:0≤actualOldNativePauliRadius432 v:=Real.sqrt_nonneg _
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],h⟩
theorem actualOldNativePauliDensityAtZero432:
    actualOldNativePauliDensity432 0=1/(2*Real.pi^2):=by
  simp [actualOldNativePauliDensity432,actualOldNativePauliRadius432]
theorem actualOldNativePauliDensityRatio432(v:Fin 3→ℝ):
    actualOldNativePauliDensity432 v/actualOldNativePauliDensity432 0=
      (Real.sinc (actualOldNativePauliRadius432 v))^2:=by
  rw [actualOldNativePauliDensityAtZero432]
  unfold actualOldNativePauliDensity432
  field_simp [Real.pi_ne_zero]
theorem actualOldNativeOwnerHaarRatioExact432(v:Fin 3→ℝ):
    XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeOwnerHaarSincRatio432
       (actualOldNativePauliRadius432 v)=
      actualOldNativePauliDensity432 v/actualOldNativePauliDensity432 0:=by
  rw [actualOldNativePauliDensityRatio432]
  unfold XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeOwnerHaarSincRatio432
  by_cases h:actualOldNativePauliRadius432 v=0
  · simp [h]
  · simp [h,Real.sinc_of_ne_zero h]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFrameVectorPart432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFrameRealPart432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFramePositiveHemisphere432
#print axioms Step17Source.Occupied.Marked.actualOldNativePauliDensityRatio432

#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnerHaarRatioExact432
