import ActualOldFrameExpSmooth432
import ActualOldFramePathMatrixGauge432
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Literal Pauli exponential tangent on a real protected germ
through zero. All claims entrywise; no choice of matrix norm.
The exact quadratic radius has zero first derivative. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix

theorem actualFrameCosSeriesAtZero432 : actualFrameCosSeries 0=1:=by
  unfold actualFrameCosSeries
  rw [tsum_eq_single 0]
  · norm_num
  · intro j hj
    simp [zero_pow hj]

theorem actualFrameSincSeriesAtZero432 : actualFrameSincSeries 0=1:=by
  unfold actualFrameSincSeries
  rw [tsum_eq_single 0]
  · norm_num
  · intro j hj
    simp [zero_pow hj]

theorem actualFrameExpAtZero432 : actualFrameExp 0=(1:Mat2):=by
  simp [actualFrameExp,actualFrameLie,actualFrameCosSeriesAtZero432,
    actualFrameSincSeriesAtZero432]

set_option backward.isDefEq.respectTransparency false in
theorem actualFrameExpFirstTangent432
    (v:ℝ→Fin 3→ℝ)(w:Fin 3→ℝ)
    (hv0:v 0=0)
    (hv:∀c,HasDerivAt (fun t=>v t c) (w c) 0)
    (i j:Fin 2):
    HasDerivAt (fun t=>actualFrameExp (v t) i j)
      (actualFrameLie w i j) 0:=by
  let s:ℝ→ℝ:=fun t=>∑c:Fin 3,(v t c)^2
  have hs0:s 0=0:=by simp [s,hv0]
  have hs:HasDerivAt s 0 0:=by
    have h:HasDerivAt s (∑c:Fin 3,2*(v 0 c)^(2-1)*w c) 0:=by
      apply HasDerivAt.fun_sum
      intro c _
      convert (hv c).pow 2 using 1 <;> first | exact rfl | norm_num [Pi.pow_apply] | funext t; rfl
    simpa [hv0] using h
  have hcR:HasDerivAt (fun t=>actualFrameCosSeries (s t)) 0 0:=by
    have h:=((actualFrameCosSeriesSmooth432.differentiable (by simp)).differentiableAt
      (x:=s 0)).hasDerivAt.comp 0 hs
    simpa [Function.comp_def] using h
  have hiR:HasDerivAt (fun t=>actualFrameSincSeries (s t)) 0 0:=by
    have h:=((actualFrameSincSeriesSmooth432.differentiable (by simp)).differentiableAt
      (x:=s 0)).hasDerivAt.comp 0 hs
    simpa [Function.comp_def] using h
  have hc:HasDerivAt (fun t=>(actualFrameCosSeries (s t):ℂ)) 0 0:=by
    simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hcR
  have hi:HasDerivAt (fun t=>(actualFrameSincSeries (s t):ℂ)) 0 0:=by
    simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hiR
  have hLie:HasDerivAt (fun t=>actualFrameLie (v t) i j)
      (actualFrameLie w i j) 0:=by
    unfold actualFrameLie
    simp only [Finset.sum_apply,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
    apply HasDerivAt.fun_sum
    intro c _
    have hC:HasDerivAt (fun t=>(v t c:ℂ)) (w c:ℂ) 0:=by
      simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hv c)
    exact hC.mul_const _
  have h:= (hc.mul_const ((1:Mat2) i j)).add (hi.mul hLie)
  have hf:((fun y => (actualFrameCosSeries (s y):ℂ) * (1:Mat2) i j) +
      (fun t => (actualFrameSincSeries (s t):ℂ)) * fun t => actualFrameLie (v t) i j)=
      (fun t=>actualFrameExp (v t) i j):=by
    funext t
    simp [actualFrameExp,s,actualFrameLie,Matrix.sum_apply,Matrix.smul_apply,
      Matrix.add_apply,Complex.real_smul,Pi.add_apply,Pi.mul_apply,smul_eq_mul]
  rw [hf] at h
  have hd:0*(1:Mat2) i j+(0*actualFrameLie (v 0) i j+
      (actualFrameSincSeries (s 0):ℂ)*actualFrameLie w i j)=actualFrameLie w i j:=by
    simp [hs0,actualFrameSincSeriesAtZero432]
  rw [hd] at h
  exact h

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFrameExpFirstTangent432
