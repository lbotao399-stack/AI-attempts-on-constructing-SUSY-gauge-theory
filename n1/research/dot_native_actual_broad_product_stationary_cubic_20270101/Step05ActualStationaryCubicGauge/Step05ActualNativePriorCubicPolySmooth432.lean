import Step05ActualNativePriorCubicPolyExpansion432
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

/-! A finite coordinate expansion of the actual old3 trilinear
bank; each coefficient is the same literal cross bank on three
numbered unit potentials. This proves differentiability without
an unbounded choice of multilinear extensions. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
variable (N:ℕ+)
local instance cubicPolyReceiverN:NeZero N.val:=⟨N.ne_zero⟩
local notation "V" => RawTopPhysicalPotential432 N.val
local notation "S" => Link N.val×Fin 3

theorem rawTopNativePriorCubicChannelDifferentiable432(bank:RawTopDirectC3Bank432)
    (hAbs:∀f c,Summable (fun z:Fin 2→LiftVector=>|bank z f c|)):
    Differentiable ℝ (rawTopDirectC3ChannelLeading432 N bank):=by
  let U:=fun q0 q1 q2:S=>Function.update (Function.update
    (fun _:Fin 3=>rawTopNativePriorCubicUnit432 N q0) 1 (rawTopNativePriorCubicUnit432 N q1))
      2 (rawTopNativePriorCubicUnit432 N q2)
  let C:=fun q0 q1 q2:S=>rawTopNativePriorCubicCross432 N bank (U q0 q1 q2)
  have hEq:(rawTopDirectC3ChannelLeading432 N bank:V→ℝ)=fun A:V=>
    ∑q0:S,∑q1:S,∑q2:S,A q0.1 q0.2*A q1.1 q1.2*A q2.1 q2.2*C q0 q1 q2:=by
    funext A
    rw [←rawTopNativePriorCubicDiagonal432 N bank,rawTopNativePriorCubicCrossPolynomial432 N bank hAbs]
    apply Finset.sum_congr rfl
    intro q0 _
    apply Finset.sum_congr rfl
    intro q1 _
    apply Finset.sum_congr rfl
    intro q2 _
    have hU:Function.update (Function.update (Function.update (fun _:Fin 3=>A) 0 (rawTopNativePriorCubicUnit432 N q0))
        1 (rawTopNativePriorCubicUnit432 N q1)) 2 (rawTopNativePriorCubicUnit432 N q2)=U q0 q1 q2:=by
      funext i
      fin_cases i <;> simp [U,Function.update]
    rw [hU]
  rw [hEq]
  have hRead(q:S):Differentiable ℝ (fun A:V=>A q.1 q.2):=by
    let P:V→L[ℝ](Fin 3→ℝ):=ContinuousLinearMap.proj (R:=ℝ) q.1
    let Q:(Fin 3→ℝ)→L[ℝ]ℝ:=ContinuousLinearMap.proj (R:=ℝ) q.2
    exact (Q.comp P).differentiable
  apply Differentiable.fun_sum
  intro q0 _
  apply Differentiable.fun_sum
  intro q1 _
  apply Differentiable.fun_sum
  intro q2 _
  exact (((hRead q0).mul (hRead q1)).mul (hRead q2)).mul (differentiable_const _)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePriorCubicChannelDifferentiable432
