import ActualOldCompactGivenMinSameRaw432
import ActualOldFrameExpSmooth432
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Actual compact small logarithm has a smooth chart near identity;
real quaternion-vector inverse, no angle/sin differentiability
at its removable singularity. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
open scoped BigOperators Matrix ContDiff Topology
open Filter
noncomputable section
local notation "V" => Fin 3 → ℝ

def actualOldQuaternionRead432(u:SU2):V:=
  ![(fundamental u 0 1).im,(fundamental u 0 1).re,(fundamental u 0 0).im]

def actualOldSincVector432(v:V):V:=
  actualFrameSincSeries (∑ c,v c^2) • v

theorem actualOldSincVectorSmooth432:ContDiff ℝ ⊤ actualOldSincVector432:=by
  unfold actualOldSincVector432
  have hs:ContDiff ℝ ⊤ (fun v:V=>∑c,v c^2):=by fun_prop
  exact (actualFrameSincSeriesSmooth432.comp hs).smul contDiff_id

theorem actualOldSincVectorDeriv432:
    HasFDerivAt actualOldSincVector432 (ContinuousLinearMap.id ℝ V) 0:=by
  let s:=fun v:V=>actualFrameSincSeries (∑ c,v c^2)
  have hs:ContDiff ℝ ⊤ s:=by
    apply actualFrameSincSeriesSmooth432.comp
    fun_prop
  have hd:HasFDerivAt s (fderiv ℝ s 0) 0:=(hs.differentiable (by simp) 0).hasFDerivAt
  have he:=hd.smul (hasFDerivAt_id (0:V))
  have hzero:s 0=1:=by simp [s,actualFrameSincZero]
  simpa [actualOldSincVector432,←show (fun v:V=>s v • v)=actualOldSincVector432 from rfl,hzero] using he

theorem actualOldSincVectorRead432(v:V):
    actualOldQuaternionRead432 (actualFrameExpGroup v)=actualOldSincVector432 v:=by
  unfold actualOldQuaternionRead432 actualOldSincVector432
  rw [actualFrameExpGroupMatrix,actualFrameExpQuat]
  funext c
  fin_cases c <;> simp [quat,Complex.add_im,Complex.add_re,Complex.mul_im,Complex.mul_re]

theorem actualOldCompactLogLocalInverse432:
    ∃χ:V→V,ContDiffAt ℝ ⊤ χ 0∧χ 0=0∧
      (∀ᶠ v in 𝓝 (0:V),χ (actualOldSincVector432 v)=v):=by
  let e:=ContinuousLinearEquiv.refl ℝ V
  have h:=actualOldSincVectorSmooth432.contDiffAt (x:=(0:V))
  have hd:HasFDerivAt actualOldSincVector432 (e:V→L[ℝ]V) 0:=actualOldSincVectorDeriv432
  have hz:actualOldSincVector432 0=0:=by simp [actualOldSincVector432]
  let χ:=h.localInverse hd (by simp)
  refine ⟨χ,?_,?_,?_⟩
  · nth_rw 1 [←hz]
    exact h.to_localInverse hd (by simp)
  · nth_rw 1 [←hz]
    exact h.localInverse_apply_image hd (by simp)
  · exact (h.hasStrictFDerivAt' hd (by simp)).eventually_left_inverse
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldSincVectorSmooth432
#print axioms Step17Source.Occupied.HardTwo.actualOldSincVectorDeriv432
#print axioms Step17Source.Occupied.HardTwo.actualOldSincVectorRead432
#print axioms Step17Source.Occupied.HardTwo.actualOldCompactLogLocalInverse432
