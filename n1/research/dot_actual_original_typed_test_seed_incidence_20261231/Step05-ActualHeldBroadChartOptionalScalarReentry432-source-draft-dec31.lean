import Step05ActualHeldRegularHaarOptionalScalarReentry432

/-! Original broad chart optional default χchart,e(a_e)-1 outside
H304. The actual ORIGINAL chosen radial profile is supplied once
per physical regular link and evaluated on SAME held coordinate.
It is defined on whole Lie algebra and thus has no χhard multiplier
of its own (primary §11.1(2)). No re-fitting/relabeling chart. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
variable {I R:Type*}[Fintype I][DecidableEq I][Fintype R]
variable {n:ℕ}[NeZero n]

def actualHeldBroadChartValue432
    (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)
    (g:ℝ)(chart:Link n→(Fin 3→ℝ)→ℝ)(z:I→ℝ)(e:Link n):ℝ:=
  chart e (fun c=>actualHeldCoordinate w A g z (e,c))

theorem actualHeldBroadChartValue_readAgreement432
    (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)
    (g:ℝ)(chart:Link n→(Fin 3→ℝ)→ℝ)(z z':I→ℝ)(e:Link n)
    (h:∀i:I,(w.loc i).1=e→z i=z' i):
    actualHeldBroadChartValue432 w A g chart z e=actualHeldBroadChartValue432 w A g chart z' e:=by
  unfold actualHeldBroadChartValue432
  congr 1
  funext c
  unfold actualHeldCoordinate
  split
  · rename_i hc
    rw [h (Classical.choose hc) (congrArg Prod.fst (Classical.choose_spec hc))]
  · rfl

def actualHeldBroadChartOptional432
    (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)
    (g:ℝ)(chart:Link n→(Fin 3→ℝ)→ℝ)(eligible required:Link n→Bool)
    (z:I→ℝ)(e:Link n):ℂ:=
  if eligible e && !required e then (actualHeldBroadChartValue432 w A g chart z e:ℂ)-1 else 0

theorem actualHeldBroadChartOptionalPlateau432
    (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)
    (g:ℝ)(chart:Link n→(Fin 3→ℝ)→ℝ)(eligible required:Link n→Bool)
    (z:I→ℝ)(e:Link n)(h:actualHeldBroadChartValue432 w A g chart z e=1):
    actualHeldBroadChartOptional432 w A g chart eligible required z e=0:=by
  simp [actualHeldBroadChartOptional432,h]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHeldBroadChartValue_readAgreement432
