import ActualOldFrameExpGroupCore432
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Actual stationary frame and compatible clip use the same entire
real cos/sinc-square series. This source evaluates them at a genuine
Euclidean radius and proves the physical SU2 chord displacement,
including radius zero. Source-only, no native replay. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualRepairCompactAngle851
 XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeAdjointPathLipschitz851
open scoped BigOperators Matrix Matrix.Norms.L2Operator

theorem actualFrameExpDisplacement (v:Fin 3→ℝ):
    ‖actualFrameExp v-1‖≤∑a,|v a|:=by
  let s:=∑a,v a^2
  let r:=Real.sqrt s
  have hs:0≤s:=Finset.sum_nonneg fun a _=>sq_nonneg (v a)
  have hr:r^2=s:=Real.sq_sqrt hs
  have hr0:0≤r:=Real.sqrt_nonneg _
  rw [←actualFrameExpGroupMatrix,←norm_sub_rev,fundamentalChordNorm]
  have hch:=chord_sq (actualFrameExpGroup v)
  have hread:(fundamental (actualFrameExpGroup v) 0 0).re=Real.cos r:=by
    rw [actualFrameExpGroupMatrix,actualFrameExpQuat]
    change (quat (actualFrameCosSeries s) _ _ _ 0 0).re=Real.cos r
    simp [quat,Complex.mul_re]
    rw [←hr,actualFrameCosSquareEval]
  rw [hread] at hch
  have hc : 1-r^2/2 ≤ Real.cos r := Real.one_sub_sq_div_two_le_cos
  have hnon:0≤chord (actualFrameExpGroup v):=Real.sqrt_nonneg _
  have hprice:chord (actualFrameExpGroup v)≤r:=by nlinarith
  apply hprice.trans
  have hsum:0≤∑a:Fin 3,|v a|:=Finset.sum_nonneg fun a _=>abs_nonneg _
  apply (sq_le_sq₀ hr0 hsum).mp
  rw [hr]
  simp only [s,Fin.sum_univ_three]
  have h0:=abs_nonneg (v 0)
  have h1:=abs_nonneg (v 1)
  have h2:=abs_nonneg (v 2)
  nlinarith [mul_nonneg h0 h1,mul_nonneg h0 h2,mul_nonneg h1 h2,
    sq_abs (v 0),sq_abs (v 1),sq_abs (v 2)]

end Step17Source.Occupied.HardTwo

#print axioms Step17Source.Occupied.HardTwo.actualFrameExpDisplacement
