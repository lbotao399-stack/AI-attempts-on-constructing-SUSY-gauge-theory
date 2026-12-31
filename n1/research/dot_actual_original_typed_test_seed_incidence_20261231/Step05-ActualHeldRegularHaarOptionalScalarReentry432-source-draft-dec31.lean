import ActualChronologicalPhysicalHeldChart432
import ActualFirstOptionalVariantRootSelection432
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Actual original regular SU(2) Haar chart density in the SAME
held active coordinate a=mean+gZ. Use only actual active regular
stored links on the genuine positive chart/outer plateau; frozen and
tree positions preserve their existing original role. H304 required
Haar ratio is not duplicated as an optional old scalar. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
variable {I R:Type*}[Fintype I][DecidableEq I][Fintype R]
variable {n:ℕ}[NeZero n]

def actualRegularHaarChartRatio432 (a:Fin 3→ℝ):ℝ:=
  let r:=Real.sqrt (∑c:Fin 3,(a c)^2)
  if r=0 then 1 else (Real.sin r/r)^2

def actualHeldRegularHaarRatio432
    (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)
    (g:ℝ)(z:I→ℝ)(e:Link n):ℝ:=
  actualRegularHaarChartRatio432 (fun c=>actualHeldCoordinate w A g z (e,c))

theorem actualHeldRegularHaarRatio_readAgreement432
    (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)
    (g:ℝ)(z z':I→ℝ)(e:Link n)
    (h:∀i:I,(w.loc i).1=e→z i=z' i):
    actualHeldRegularHaarRatio432 w A g z e=actualHeldRegularHaarRatio432 w A g z' e:=by
  unfold actualHeldRegularHaarRatio432
  congr 1
  funext c
  unfold actualHeldCoordinate
  split
  · rename_i hc
    rw [h (Classical.choose hc) (congrArg Prod.fst (Classical.choose_spec hc))]
  · rfl

/-- On a genuine positive outer-profile plateau the original
negative-log Haar exponent is -log J/J0, hence its one Mayer is
the actual chart ratio minus one. Outside that plateau the caller
must retain the original protected exponent, not this formula. -/
theorem actualRegularHaarMayer_eq432 (a:Fin 3→ℝ)
    (h:0<actualRegularHaarChartRatio432 a):
    actualFirstOptionalExponentMayer432 (-(Real.log (actualRegularHaarChartRatio432 a):ℂ))=
      (actualRegularHaarChartRatio432 a:ℂ)-1:=by
  unfold actualFirstOptionalExponentMayer432
  rw [neg_neg,←Complex.ofReal_exp,Real.exp_log h]

def actualHeldRegularHaarOptional432
    (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)
    (g:ℝ)(eligible required:Link n→Bool)(z:I→ℝ)(e:Link n):ℂ:=
  if eligible e && !required e then (actualHeldRegularHaarRatio432 w A g z e:ℂ)-1 else 0

theorem actualHeldRegularHaarOptional_requiredZero432
    (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) R)
    (g:ℝ)(eligible required:Link n→Bool)(z:I→ℝ)(e:Link n)
    (h:required e=true):
    actualHeldRegularHaarOptional432 w A g eligible required z e=0:=by
  simp [actualHeldRegularHaarOptional432,h]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHeldRegularHaarRatio_readAgreement432
