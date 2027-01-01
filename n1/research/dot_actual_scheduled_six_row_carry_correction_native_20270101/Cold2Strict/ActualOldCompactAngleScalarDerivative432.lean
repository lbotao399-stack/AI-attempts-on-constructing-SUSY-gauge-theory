import ActualOldCompactRootLog432
import ActualFrameExpFirstTangent432
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Original physical quaternion scalar derivative under genuine
common-left exp(tX), with exact physical iPauli component order. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualRepairCompactAngle851
open scoped Matrix BigOperators
noncomputable section

def actualOldCompactVector432(u:SU2):Fin 3→ℝ:=
  ![(fundamental u 0 1).im,(fundamental u 0 1).re,(fundamental u 0 0).im]

theorem actualOldCompactScalarLieProduct432(u:SU2)(X:Fin 3→ℝ):
    ((actualFrameLie X*fundamental u) 0 0).re=
      -∑c:Fin 3,X c*actualOldCompactVector432 u c:=by
  let z:=fundamental u 0 0
  let w:=fundamental u 0 1
  have hu:fundamental u=!![z,w;-star w,star z]:=fundamental_form u
  simp only [actualOldCompactVector432,Fin.sum_univ_three]
  change ((actualFrameLie X*fundamental u) 0 0).re=
      -(X 0*w.im+X 1*w.re+X 2*z.im)
  rw [hu]
  simp [actualFrameLie,Fin.sum_univ_three,Matrix.mul_apply,Fin.sum_univ_two,
    Matrix.smul_apply,colorBasis,Complex.mul_re,Complex.mul_im,Complex.add_re,
    Complex.add_im,Complex.neg_re,Complex.neg_im,Complex.conj_re,Complex.conj_im]
  ring

theorem actualOldCompactScalarLeftExpDerivative432(u:SU2)(X:Fin 3→ℝ):
    HasDerivAt (fun t:ℝ=>(fundamental (actualFrameExpGroup (t • X)*u) 0 0).re)
      (-∑c:Fin 3,X c*actualOldCompactVector432 u c) 0:=by
  have hv:∀c,HasDerivAt (fun t:ℝ=>(t • X) c) (X c) 0:=by
    intro c
    simpa [Pi.smul_apply,smul_eq_mul] using (hasDerivAt_id 0).mul_const (X c)
  have he:∀j:Fin 2,HasDerivAt (fun t:ℝ=>actualFrameExp (t • X) 0 j)
      (actualFrameLie X 0 j) 0:=fun j=>actualFrameExpFirstTangent432 (fun t=>t • X) X (by simp) hv 0 j
  have hs:HasDerivAt (fun t:ℝ=>∑j:Fin 2,actualFrameExp (t • X) 0 j*fundamental u j 0)
      (∑j:Fin 2,actualFrameLie X 0 j*fundamental u j 0) 0:=by
    apply HasDerivAt.fun_sum
    intro j _
    exact (he j).mul_const _
  have hr:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hs
  rw [show (-∑c:Fin 3,X c*actualOldCompactVector432 u c)=((actualFrameLie X*fundamental u) 0 0).re from
    (actualOldCompactScalarLieProduct432 u X).symm]
  have hfun:(⇑Complex.reCLM ∘ fun t:ℝ=>∑j:Fin 2,actualFrameExp (t • X) 0 j*fundamental u j 0)=
      (fun t:ℝ=>(fundamental (actualFrameExpGroup (t • X)*u) 0 0).re):=by
    funext t
    simp [Function.comp_def,fund_mul,actualFrameExpGroupMatrix,Matrix.mul_apply]
  rw [hfun] at hr
  exact hr
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldCompactScalarLeftExpDerivative432
