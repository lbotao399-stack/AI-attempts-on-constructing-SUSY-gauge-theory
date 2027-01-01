import ActualHistoryExteriorLiftPhysicalBox432
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Analytic.Linear

/-! Actual struck complex coordinate derivative in histAnalyticDiv
is precisely the actual Fréchet derivative applied to one physical
unit coordinate. Holomorphic input gives analytic partial on the
same open domain. Source-only. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set Filter
open scoped Topology

def actualHistCoordinateSingle432 (i:Fin 4):ℂ→L[ℂ]HistMomentum:=
  ContinuousLinearMap.single ℂ (fun _:Fin 4=>ℂ) i

theorem actualHistUpdateCoordinateAffine432 (p:HistMomentum)(i:Fin 4)(z:ℂ):
    Function.update p i z=p+actualHistCoordinateSingle432 i (z-p i):=by
  funext j
  by_cases h:j=i
  · subst j
    simp [actualHistCoordinateSingle432,Pi.add_apply]
  · simp [actualHistCoordinateSingle432,Function.update_of_ne h,Pi.add_apply,Pi.single_eq_of_ne h]

/-- Exact actual differential in one stored complex momentum
coordinate, mapping the literal p_i to itself. -/
theorem actualHistoryMomentumPartialFDeriv432 (f:HistMomentum→ℂ)
    (p:HistMomentum)(i:Fin 4)(hf:DifferentiableAt ℂ f p):
    histMomentumPartial f i p=fderiv ℂ f p (actualHistCoordinateSingle432 i 1):=by
  let L:=actualHistCoordinateSingle432 i
  have hL:HasDerivAt (fun z:ℂ=>L (z-p i)) (L 1) (p i):=by
    have hh:=L.hasFDerivAt.comp_hasDerivAt (p i) ((hasDerivAt_id (p i)).sub_const (p i))
    convert hh using 1 <;> first | rfl | simp [Function.comp_apply,id_eq]
    all_goals (funext z; rfl)
  have hu:HasDerivAt (fun z:ℂ=>Function.update p i z) (L 1) (p i):=by
    simpa only [actualHistUpdateCoordinateAffine432,L] using hL.const_add p
  have hg:HasFDerivAt f (fderiv ℂ f p) (Function.update p i (p i)):=by
    rw [Function.update_eq_self]
    exact hf.hasFDerivAt
  exact (hg.comp_hasDerivAt (p i) hu).deriv

/-- Exact partial derivative analytic on the actual open domain,
using actual equality in the entire neighborhood, not global f. -/
theorem actualHistoryMomentumPartialAnalytic432 (D:Set HistMomentum)(hOpen:IsOpen D)
    (f:HistMomentum→ℂ)(h:AnalyticOnNhd ℂ f D)(i:Fin 4):
    AnalyticOnNhd ℂ (histMomentumPartial f i) D:=by
  intro p hp
  let L:((HistMomentum→L[ℂ]ℂ)→L[ℂ]ℂ):=ContinuousLinearMap.apply ℂ ℂ (actualHistCoordinateSingle432 i 1)
  have ha:AnalyticAt ℂ (fun q=>L (fderiv ℂ f q)) p:=
    (L.analyticAt (fderiv ℂ f p)).comp (h p hp).fderiv
  apply ha.congr
  filter_upwards [hOpen.mem_nhds hp] with q hq
  exact (actualHistoryMomentumPartialFDeriv432 f q i (h q hq).differentiableAt).symm

/-- Physical coordinate line and every struck derivative are
continuous on the actual compact parameter interval. -/
theorem actualHistoryMomentumPartialLineContinuous432
    (D:Set HistMomentum)(hDom:ActualHistLiftLocalDomain432 D)
    (f:HistMomentum→ℂ)(h:AnalyticOnNhd ℂ f D)(p:HistMomentum)(hp:p∈D)(i:Fin 4):
    ContinuousOn (fun t:ℝ=>histMomentumPartial f i (histMomentumLine p i t)) (uIcc 0 1):=by
  have hc:Continuous (fun t:ℝ=>histMomentumLine p i t):=by
    unfold histMomentumLine
    apply continuous_pi
    intro j
    by_cases h:j=i
    · subst j
      simp only [Function.update_self]
      fun_prop
    · simpa [Function.update_of_ne h] using (continuous_const:Continuous fun t:ℝ=>p j)
  have ha:=actualHistoryMomentumPartialAnalytic432 D hDom.isOpen f h i
  intro t ht
  exact ((ha _ (hDom.line p hp i t ht)).continuousAt.comp hc.continuousAt).continuousWithinAt

/-- Actual chain derivative existence along the literal struck line. -/
theorem actualHistoryMomentumLineDifferentiable432
    (D:Set HistMomentum)(hDom:ActualHistLiftLocalDomain432 D)
    (f:HistMomentum→ℂ)(h:AnalyticOnNhd ℂ f D)(p:HistMomentum)(hp:p∈D)(i:Fin 4)
    (t:ℝ)(ht:t∈uIcc 0 1):
    DifferentiableAt ℂ (fun z:ℂ=>f (Function.update p i z)) ((t:ℂ)*p i):=by
  change DifferentiableAt ℂ (fun z:ℂ=>f (Function.update p i z)) _
  have hf:=(h _ (hDom.line p hp i t ht)).differentiableAt
  have hUpdate:DifferentiableAt ℂ (fun z:ℂ=>Function.update p i z) ((t:ℂ)*p i):=by
    simp_rw [actualHistUpdateCoordinateAffine432]
    fun_prop
  change DifferentiableAt ℂ f (Function.update p i ((t:ℂ)*p i)) at hf
  exact hf.comp ((t:ℂ)*p i) hUpdate

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistoryMomentumPartialAnalytic432
#print axioms Step17Source.Occupied.HardTwo.actualHistoryMomentumPartialLineContinuous432
