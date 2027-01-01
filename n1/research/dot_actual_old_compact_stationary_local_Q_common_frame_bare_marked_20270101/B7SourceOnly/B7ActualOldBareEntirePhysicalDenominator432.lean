import XuGap.ActualFiniteSU2OverlapU01
import Mathlib.Analysis.SpecialFunctions.Complex.Exponential
import Mathlib.Tactic

/-! Actual original old bare A denominator, same unnormalized collar
and massless Pfaffian. Exact complex continuation at real β. No volume-uniform
compensated estimate or holomorphy asserted in this source-only client. -/
noncomputable section
namespace B7ActualOldBarePartition
open XuGap.ActualFiniteSU2OverlapU01 MeasureTheory
open scoped BigOperators
variable {n:ℕ}[NeZero n]

def faceTrace (U:Config n):ℝ :=
  ∑ x:Site n, ∑ μ:Fin 4, ∑ ν:Fin 4,
    if μ<ν then traceReal (plaquette U x μ ν)/2 else 0

def faceCollar (U:Config n):ℝ :=
  ∏ x:Site n, ∏ μ:Fin 4, ∏ ν:Fin 4,
    if μ<ν then collar (plaquette U x μ ν) else 1

def bareEntireA (z:ℂ):ℂ :=
  ∫ U:Config n,Complex.exp (z*(faceTrace U:ℂ))*(faceCollar U:ℂ)*vacuum U 0 ∂linkMeasure n

theorem real_gauge_factor (β:ℝ)(U:Config n):
    gaugeDensity β U=Real.exp (β*faceTrace U)*faceCollar U:=by
  classical
  unfold gaugeDensity faceTrace faceCollar
  simp only [Finset.mul_sum,Real.exp_sum]
  simp only [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro x hx
  apply Finset.prod_congr rfl
  intro μ hμ
  apply Finset.prod_congr rfl
  intro ν hν
  by_cases h:μ<ν
  · simp [h,plaquetteWeight]
    congr 2
    ring
  · simp [h]

theorem bareEntireA_real (β:ℝ):
    bareEntireA (n:=n) β=denominator (n:=n) β 0:=by
  unfold bareEntireA denominator
  apply integral_congr_ae
  filter_upwards [] with U
  rw [real_gauge_factor]
  push_cast
  rw [Complex.ofReal_exp]

end B7ActualOldBarePartition
