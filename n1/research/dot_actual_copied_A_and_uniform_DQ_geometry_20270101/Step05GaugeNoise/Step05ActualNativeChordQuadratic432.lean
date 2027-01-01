import Step05ActualNativeColorQuaternionRead432
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Exact quadratic coefficient of the original positive trace
deficit at an actual identity SU2 curve. The physical unit
quaternion identity provides the entire second coefficient;
there is no differentiating the chord norm. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativeCurvatureChord851
open scoped Matrix ContDiff Topology BigOperators
open Filter
noncomputable section

theorem rawTopSecondDerivativeProduct432(f g:ℝ→ℝ)(hf:ContDiffAt ℝ 2 f 0)(hg:ContDiffAt ℝ 2 g 0):
    iteratedDeriv 2 (fun s=>f s*g s) 0=
      f 0*iteratedDeriv 2 g 0+2*deriv f 0*deriv g 0+iteratedDeriv 2 f 0*g 0:=by
  rw [iteratedDeriv_fun_mul hf hg]
  norm_num [Finset.sum_range_succ,iteratedDeriv_zero,iteratedDeriv_one]

theorem rawTopNativeTraceDeficitQuadratic432(u:ℝ→SU2)(h0:u 0=1)
    (hQ:∀i j,ContDiffAt ℝ ⊤ (fun s=>fundamental (u s) i j) 0):
    iteratedFDeriv ℝ 2 (fun s=>2-traceReal (fundamental (u s))) 0 (fun _=>1)/2=
      ∑ c:Fin 3,(deriv (fun s=>actualOldQuaternionRead432 (u s) c) 0)^2:=by
  let a:=fun s:ℝ=>(fundamental (u s) 0 0).re
  let v:=fun c:Fin 3=>fun s:ℝ=>actualOldQuaternionRead432 (u s) c
  let W:=fun s:ℝ=>2-traceReal (fundamental (u s))
  have ha:ContDiffAt ℝ ⊤ a 0:=Complex.reCLM.contDiff.contDiffAt.comp _ (hQ 0 0)
  have hv:∀c:Fin 3,ContDiffAt ℝ ⊤ (v c) 0:=by
    intro c
    fin_cases c
    · exact Complex.imCLM.contDiff.contDiffAt.comp _ (hQ 0 1)
    · exact Complex.reCLM.contDiff.contDiffAt.comp _ (hQ 0 1)
    · exact Complex.imCLM.contDiff.contDiffAt.comp _ (hQ 0 0)
  have hW:ContDiffAt ℝ ⊤ W 0:=by
    simp only [W,traceReal_eq]
    exact contDiffAt_const.sub (contDiffAt_const.mul ha)
  have ha0:a 0=1:=by simp [a,h0,fund_one]
  have hv0:∀c:Fin 3,v c 0=0:=by
    intro c
    fin_cases c <;> simp [v,h0,fund_one,actualOldQuaternionRead432]
  have hW0:W 0=0:=by simp [W,traceReal_eq,h0,fund_one]
  have hWmin:IsLocalMin W 0:=by
    apply Eventually.of_forall
    intro s
    rw [hW0]
    unfold W
    rw [traceReal_eq,←chord_sq]
    positivity
  have hW1:deriv W 0=0:=hWmin.deriv_eq_zero
  have he:(fun s:ℝ=>∑c:Fin 3,(v c s)^2)=(fun s:ℝ=>(1/2:ℝ)*(W s*(1+a s))):=by
    funext s
    have hh:=physicalUnitNorm (u s)
    simp only [v,actualOldQuaternionRead432,Fin.sum_univ_three,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,W,traceReal_eq,a]
    nlinarith
  have hd:=congrArg (fun f:ℝ→ℝ=>iteratedDeriv 2 f 0) he
  rw [iteratedDeriv_fun_sum (fun c _=>(hv c).pow 2 |>.of_le (by simp)),
      iteratedDeriv_const_mul_field] at hd
  have hsum:∀c:Fin 3,iteratedDeriv 2 (fun s=>(v c s)^2) 0=2*(deriv (v c) 0)^2:=by
    intro c
    simp only [pow_two]
    rw [rawTopSecondDerivativeProduct432 _ _ ((hv c).of_le (by simp)) ((hv c).of_le (by simp)),hv0]
    ring
  simp_rw [hsum] at hd
  rw [rawTopSecondDerivativeProduct432 _ _ (hW.of_le (by simp)) ((contDiffAt_const.add ha).of_le (by simp)),hW0,hW1,ha0] at hd
  change iteratedFDeriv ℝ 2 W 0 (fun _=>1)/2=_
  rw [←iteratedDeriv_eq_iteratedFDeriv]
  rw [←Finset.mul_sum] at hd
  change iteratedDeriv 2 W 0/2=∑ c:Fin 3,(deriv (v c) 0)^2
  linarith

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.rawTopSecondDerivativeProduct432
#print axioms Step17Source.Occupied.HardTwo.rawTopNativeTraceDeficitQuadratic432
