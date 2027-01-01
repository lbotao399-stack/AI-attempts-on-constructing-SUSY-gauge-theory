import ActualCompatibleSmoothClip432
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

theorem actualFrameCosSquareEval (r:ℝ):
    actualFrameCosSeries (r^2)=Real.cos r:=by
  rw [Real.cos_eq_tsum]
  unfold actualFrameCosSeries
  apply tsum_congr
  intro j
  rw [←pow_mul]

theorem actualFrameSincSquareEval (r:ℝ)(hr:r≠0):
    actualFrameSincSeries (r^2)=Real.sin r/r:=by
  rw [eq_div_iff hr]
  unfold actualFrameSincSeries
  rw [←tsum_mul_right,Real.sin_eq_tsum]
  apply tsum_congr
  intro j
  rw [←pow_mul]
  have hpow:r^(2*j+1)=r^(2*j)*r:=pow_succ r (2*j)
  rw [hpow]
  ring

theorem actualFrameSincZero:actualFrameSincSeries 0=1:=by
  unfold actualFrameSincSeries
  rw [tsum_eq_single 0]
  · norm_num
  · intro j hj
    simp [zero_pow hj]

theorem actualFrameExpQuat (v:Fin 3→ℝ):
    actualFrameExp v=quat
      (actualFrameCosSeries (∑a,v a^2))
      (actualFrameSincSeries (∑a,v a^2)*v 2)
      (actualFrameSincSeries (∑a,v a^2)*v 1)
      (actualFrameSincSeries (∑a,v a^2)*v 0):=by
  unfold actualFrameExp actualFrameLie quat
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three,Matrix.one_apply,Matrix.smul_apply] <;> push_cast <;> ring

theorem actualFrameExpUnitNorm (v:Fin 3→ℝ):
    let s:=∑a,v a^2
    actualFrameCosSeries s^2+
      (actualFrameSincSeries s*v 2)^2+
      (actualFrameSincSeries s*v 1)^2+
      (actualFrameSincSeries s*v 0)^2=1:=by
  dsimp
  let s:=∑a,v a^2
  let r:=Real.sqrt s
  have hs:0≤s:=Finset.sum_nonneg fun a _=>sq_nonneg (v a)
  have hr:r^2=s:=Real.sq_sqrt hs
  have hsum:s=v 0^2+v 1^2+v 2^2:=by simp [s,Fin.sum_univ_three]
  change actualFrameCosSeries s^2+(actualFrameSincSeries s*v 2)^2+
    (actualFrameSincSeries s*v 1)^2+(actualFrameSincSeries s*v 0)^2=1
  by_cases hz:r=0
  · have hz':s=0:=by simpa [hz] using hr.symm
    have h0:v 0=0:=by nlinarith [sq_nonneg (v 1),sq_nonneg (v 2)]
    have h1:v 1=0:=by nlinarith [sq_nonneg (v 0),sq_nonneg (v 2)]
    have h2:v 2=0:=by nlinarith [sq_nonneg (v 0),sq_nonneg (v 1)]
    rw [hz',show actualFrameCosSeries 0=1 by simpa using actualFrameCosSquareEval 0,h0,h1,h2]
    norm_num
  · rw [←hr,actualFrameCosSquareEval,actualFrameSincSquareEval _ hz]
    have hsum':v 0^2+v 1^2+v 2^2=r^2:=hsum.symm.trans hr.symm
    calc
      _=Real.cos r^2+(Real.sin r/r)^2*(v 0^2+v 1^2+v 2^2):=by ring
      _=Real.cos r^2+Real.sin r^2:=by rw [hsum']; field_simp
      _=1:=by nlinarith [Real.sin_sq_add_cos_sq r]

/-- Actual entire series realizes the exact compact group element;
no square root or angle division is used in the matrix definition. -/
def actualFrameExpGroup (v:Fin 3→ℝ):SU2:=
  let s:=∑a,v a^2
  unitQuat (actualFrameCosSeries s)
    (actualFrameSincSeries s*v 2) (actualFrameSincSeries s*v 1)
    (actualFrameSincSeries s*v 0) (actualFrameExpUnitNorm v)

theorem actualFrameExpGroupMatrix (v:Fin 3→ℝ):
    fundamental (actualFrameExpGroup v)=actualFrameExp v:=by
  unfold actualFrameExpGroup
  rw [unitQuat_fund,actualFrameExpQuat]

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
