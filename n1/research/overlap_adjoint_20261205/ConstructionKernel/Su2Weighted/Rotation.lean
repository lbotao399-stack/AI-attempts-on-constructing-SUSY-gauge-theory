import Su2Weighted.Marks
import XuGap.WardAxes

/-! The ambient derivative is the derivative of the genuine left SU(2) rotation in the original adjoint representation. All three physical link generators are included. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

open Measured

structure Rotation (n : ℕ) where
  site : Link n
  path : LinkRotation n
  off : ∀ e, e ≠ site → ∀ t, path.g t e = 1

def axisRotation (e : Link n) (i : Fin 3) : Rotation n where
  site := e
  path := colorRotation e i
  off d hd t := by simp [colorRotation,singleCurve,hd]

def tangent (d : Rotation n) : Mark n :=
  (d.site,velocity d.path.flow (fun U => actual U d.site) 1)

theorem along_actual (R : LinkRotation n) (U : Config n) :
    Along R.flow actual U := by
  apply along_pi
  intro e
  apply along_matrix
  intro i j
  exact (along_color R U e i j).toComplex

theorem at_unit (d : Rotation n) :
    HasDerivAt (fun t => adMatrix (d.path.g t d.site)) (tangent d).2 0 := by
  have hh : Along d.path.flow (fun U => actual U d.site) 1 :=
    along_matrix fun i j => (along_color d.path 1 d.site i j).toComplex
  have hb := hh.at_zero
  change HasDerivAt (fun t => actual (d.path.g t * 1) d.site) _ _ at hb
  simpa only [mul_one] using hb

theorem at_field (d : Rotation n) (U : Config n) :
    HasDerivAt (fun t => actual (d.path.flow.move t U)) (direction (tangent d) (actual U)) 0 := by
  apply hasDerivAt_pi.mpr
  intro e
  change HasDerivAt (fun t => adMatrix (d.path.g t e * U e))
    (if e = d.site then (tangent d).2 * actual U e else 0) 0
  by_cases he : e = d.site
  · subst e
    simp only [if_true,adjoint_mul]
    exact (at_unit d).mul_const _
  simp only [if_neg he,d.off _ he,one_mul]
  exact hasDerivAt_const _ _

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

def original : List (Rotation n) → (Config n → E) → Config n → E
  | [], F, U => F U
  | d::L, F, U => velocity d.path.flow (original L F) U

theorem original_eq {U : Config n} {F : Links n → E} (h : AnalyticAt ℂ F (actual U))
    (L : List (Rotation n)) :
    original L (fun V => F (actual V)) U = jet (L.map tangent) F (actual U) := by
  induction L generalizing U with
  | nil => rfl
  | cons d L ih =>
    rw [original,velocity,List.map_cons,jet]
    have hc := (analytic_jet h (L.map tangent)).differentiableAt.hasFDerivAt.restrictScalars ℝ
    have hd := hc.comp_hasDerivAt_of_eq (0:ℝ) (at_field d U) (by rw [d.path.flow.zero])
    apply HasDerivAt.deriv
    apply hd.congr_of_eventuallyEq
    have ht : Tendsto (fun t => actual (d.path.flow.move t U)) (𝓝 0) (𝓝 (actual U)) := by
      simpa only [ContinuousAt,d.path.flow.zero] using (at_field d U).continuousAt
    filter_upwards [ht.eventually h.eventually_analyticAt] with t he
    exact ih he

end XuGap.Su2Construction.Weighted
end
