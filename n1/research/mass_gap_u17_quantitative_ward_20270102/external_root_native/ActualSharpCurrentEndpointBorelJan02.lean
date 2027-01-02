import B7ActualOldOneUsedRatio432
import B7ActualOldGammaOptionalScalarPartition432
import ActualCorrectedFreshShortRadialGermJan02
import ActualCorrectedFreshUnscaledGradesJan02
import Mathlib.MeasureTheory.Group.Arithmetic

/-! Actual sharp-physical ζ=1 current source Borel. On the
nonzero protected branch the exact original one-Mayer identity
returns the original numerical endpoint. Thus hFactorMeas at
physical ζ=1 does NOT need a separate measurable-parametric
Taylor coefficient callback. All grades still required for marked
analytic price extraction; this only discharges the numerical
physical point's Borel receiver. No native coimport replay. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualPhysicalWindowResidual851
  XuGap.ActualFiniteSU2OverlapU01
open Matrix MeasureTheory
open scoped BigOperators Matrix
noncomputable section

section Radial
variable {Z:Type*}[MeasurableSpace Z]
theorem actualSharpRadialClassicalMayerOneBorelJan02
    (F:Z→ℝ→ℂ)(β:ℂ)(outer:Z→ℝ)
    (hOuter:Measurable outer)(hValue:Measurable (fun z=>F z 1))
    (h0:∀z,outer z≠0→actualOldShortTaylor432 (F z) 0=0)
    (h1:∀z,outer z≠0→actualOldShortTaylor432 (F z) 1=0):
    Measurable (fun z=>actualCorrectedRadialClassicalMayerJan02 (F z) β (outer z) 1):=by
  have hEq:(fun z=>actualCorrectedRadialClassicalMayerJan02 (F z) β (outer z) 1)=
      fun z=>if outer z=0 then 0 else Complex.exp (-β*(outer z:ℂ)*F z 1)-1:=by
    funext z
    by_cases hz:outer z=0
    · simp [actualCorrectedRadialClassicalMayerJan02,hz]
    · exact actualCorrectedRadialClassicalMayerOneJan02 (F z) β (outer z)
        (h0 z hz) (h1 z hz)
  rw [hEq]
  exact measurable_const.piecewise (measurableSet_eq_fun hOuter measurable_const)
    ((Complex.continuous_exp.measurable.comp
      ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp hOuter)).mul hValue)).sub_const _)

theorem actualSharpRadialUnscaledMayerOneBorelJan02
    (F:Z→ℝ→ℂ)(outer:Z→ℝ)
    (hOuter:Measurable outer)(hValue:Measurable (fun z=>F z 1))
    (h0:∀z,outer z≠0→actualOldShortTaylor432 (F z) 0=0)
    (h1:∀z,outer z≠0→actualOldShortTaylor432 (F z) 1=0):
    Measurable (fun z=>actualCorrectedRadialUnscaledMayerJan02 (F z) (outer z) 1):=by
  have hEq:(fun z=>actualCorrectedRadialUnscaledMayerJan02 (F z) (outer z) 1)=
      fun z=>if outer z=0 then 0 else Complex.exp (-(outer z:ℂ)*F z 1)-1:=by
    funext z
    by_cases hz:outer z=0
    · simp [actualCorrectedRadialUnscaledMayerJan02,hz]
    · exact actualCorrectedRadialUnscaledMayerOneJan02 (F z) (outer z) (h0 z hz) (h1 z hz)
  rw [hEq]
  exact measurable_const.piecewise (measurableSet_eq_fun hOuter measurable_const)
    ((Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp hOuter).neg.mul hValue)).sub_const _)
end Radial

section Ratio
variable {I G Γ:Type*}[Fintype I][DecidableEq I][Fintype G][DecidableEq G][Fintype Γ]

/-- Literal one or two true physical endpoints, with all full
Gram/window chain coefficients fixed on this held chart. -/
theorem actualRatioExponentBorelJan02
    (A:Matrix G G ℝ)(O:NativeWindowRoster G)(source:G→ℝ)
    (β:ℂ)(g:ℝ)(loc:I↪G)(q:RatioLabel G I):
    Measurable (fun z:I→ℝ=>ratioExponent A O source β g loc z q):=by
  cases q with
  | linear i=>
    simp only [ratioExponent,ratioEndpoints,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one]
    exact measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply i))
  | quadratic i j x l=>
    simp only [ratioExponent,ratioEndpoints,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one]
    exact measurable_const.mul
      ((Complex.continuous_ofReal.measurable.comp (measurable_pi_apply i)).mul
        (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply j)))

theorem actualSelectedRatioMayerBorelJan02
    (A:Matrix G G ℝ)(O:NativeWindowRoster G)(source:G→ℝ)
    (β:ℂ)(g:ℝ)(loc:I↪G)(lab:Γ↪RatioLabel G I)(j:Γ):
    Measurable (selectedRatioMayer A O source β g loc lab j):=by
  unfold selectedRatioMayer
  exact (Complex.continuous_exp.measurable.comp
    (actualRatioExponentBorelJan02 A O source β g loc (lab j))).sub_const _
end Ratio

section UsedRatio
variable {I R Γ:Type*}[Fintype I][DecidableEq I][Fintype R][Fintype Γ]
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I R)
variable (L:ℕ)(r:ℝ)
variable (lab:Γ↪RatioLabel (Link N.val×Fin 3) I)
variable (hEnds:∀γ i,i∈ratioEndpoints (lab γ)→i∈A.used)

theorem actualOldOneUsedRatioMayerBorelJan02(β:ℂ)(j:Γ):
    Measurable (actualOldOneUsedRatioMayer432 A L r lab hEnds β j):=by
  unfold actualOldOneUsedRatioMayer432
  exact actualSelectedRatioMayerBorelJan02 _ _ _ _ _ _ _ _
end UsedRatio

end
end Step17Source.Occupied.Marked
