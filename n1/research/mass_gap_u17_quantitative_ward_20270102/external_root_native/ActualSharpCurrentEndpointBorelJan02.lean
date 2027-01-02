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
    (hOuter:Measurable outer)
    (hValue:Measurable (fun z=>if outer z=0 then 0 else F z 1))
    (h0:∀z,outer z≠0→actualOldShortTaylor432 (F z) 0=0)
    (h1:∀z,outer z≠0→actualOldShortTaylor432 (F z) 1=0):
    Measurable (fun z=>actualCorrectedRadialClassicalMayerJan02 (F z) β (outer z) 1):=by
  have hEq:(fun z=>actualCorrectedRadialClassicalMayerJan02 (F z) β (outer z) 1)=
      fun z=>Complex.exp (-β*(outer z:ℂ)*(if outer z=0 then 0 else F z 1))-1:=by
    funext z
    by_cases hz:outer z=0
    · simp [actualCorrectedRadialClassicalMayerJan02,hz]
    · rw [actualCorrectedRadialClassicalMayerOneJan02 (F z) β (outer z)
        (h0 z hz) (h1 z hz)]
      simp [hz]
  rw [hEq]
  exact (Complex.continuous_exp.measurable.comp
    ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp hOuter)).mul hValue)).sub_const _

theorem actualSharpRadialUnscaledMayerOneBorelJan02
    (F:Z→ℝ→ℂ)(outer:Z→ℝ)
    (hOuter:Measurable outer)
    (hValue:Measurable (fun z=>if outer z=0 then 0 else F z 1))
    (h0:∀z,outer z≠0→actualOldShortTaylor432 (F z) 0=0)
    (h1:∀z,outer z≠0→actualOldShortTaylor432 (F z) 1=0):
    Measurable (fun z=>actualCorrectedRadialUnscaledMayerJan02 (F z) (outer z) 1):=by
  have hEq:(fun z=>actualCorrectedRadialUnscaledMayerJan02 (F z) (outer z) 1)=
      fun z=>Complex.exp (-(outer z:ℂ)*(if outer z=0 then 0 else F z 1))-1:=by
    funext z
    by_cases hz:outer z=0
    · simp [actualCorrectedRadialUnscaledMayerJan02,hz]
    · rw [actualCorrectedRadialUnscaledMayerOneJan02 (F z) (outer z) (h0 z hz) (h1 z hz)]
      simp [hz]
  rw [hEq]
  exact (Complex.continuous_exp.measurable.comp
    ((Complex.continuous_ofReal.measurable.comp hOuter).neg.mul hValue)).sub_const _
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

section DirectBase
open XuGap.NativeSchwartz XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualOrdinaryProjectedComponentWindow851
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed:Type}[Fintype Seed]
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)
local notation "Owner"=>originalFullSeedComponent851 sites r
local instance : DecidableEq Owner:=Classical.decEq _
variable {E K Optional:Type}[Fintype E][DecidableEq E][DecidableEq K][DecidableEq Optional]
variable (mult:E→ℕ)(Kset:Finset K)(O:Finset Optional)
local notation "Bset"=>actualOldGlobalFullOwnerRoster432 sites r
local notation "Bank"=>actualOccupiedSelectedBank mult Bset Kset O
local notation "Key"=>ActualSelectedGasKey Bank
variable (L:ℕ)(cutN:Paper.Lattice N)
variable (read0:Key→ActualOrdinaryDecoratedRead N.val M.val)
local notation "Read"=>actualOldGlobalOwnerDecoratedGraphRead432 sites r mult Kset O cutN read0
local notation "Comp"=>ActualPhysicalComponent N M L cutN Bank Read
variable (c:Comp){γ:Type}[Fintype γ](ratioKey:γ↪Optional)
variable {Z:Type*}[MeasurableSpace Z]
/-- No numerical zero filtering or extra Gaussian: literal
nonratio selected finite product with its one true rare prefix. -/
theorem actualOldGammaNonRatioBaseBorelJan02
    (v:Optional→Z→ℂ)(extra:Z→ℂ)
    (hv:∀q,Measurable (v q))(he:Measurable extra):
    Measurable (actualOldGammaNonRatioBase432 sites r mult Kset O L cutN read0 c ratioKey v extra):=by
  unfold actualOldGammaNonRatioBase432
  exact (Finset.measurable_fun_prod _ (fun q _=>hv q)).mul he
end DirectBase

end
end Step17Source.Occupied.Marked
