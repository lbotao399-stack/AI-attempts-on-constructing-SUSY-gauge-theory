import Su2Weighted.Holomorphic
import Mathlib.Analysis.Complex.Liouville

/-! Ordered invariant derivatives. The velocity depends on the current link, so repeated marks at a link retain their order. -/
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

abbrev Mark (n : ℕ) := Link n × ColorM

def direction (d : Mark n) (Z : Links n) : Links n :=
  fun e => if e = d.1 then d.2 * Z e else 0

theorem direction_analytic (d : Mark n) (Z : Links n) :
    AnalyticAt ℂ (direction d) Z := by
  apply AnalyticAt.pi (f:=fun e W => direction d W e)
  intro e
  unfold direction
  split
  · exact analyticAt_const.fun_mul (analytic_link _ _)
  exact analyticAt_const

theorem direction_support (d : Mark n) (Z : Links n) (z : ℂ) :
    Except d.1 (Z + z • direction d Z) Z := by
  intro e he
  simp [direction,he]

theorem direction_norm (d : Mark n) (Z : Links n) (h : ∀ e, ‖Z e‖ ≤ 2) :
    ‖direction d Z‖ ≤ 2 * ‖d.2‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2 * ‖d.2‖)).mpr
  intro e
  rw [direction]
  split
  · exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (h e) (norm_nonneg _)).trans_eq
      (by ring))
  rw [norm_zero]
  positivity

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup G] [NormedSpace ℂ G]

def jet : List (Mark n) → (Links n → E) → Links n → E
  | [], F, Z => F Z
  | d::L, F, Z => fderiv ℂ (jet L F) Z (direction d Z)

theorem analytic_jet {Z : Links n} {F : Links n → E} (h : AnalyticAt ℂ F Z)
    (L : List (Mark n)) : AnalyticAt ℂ (jet L F) Z := by
  induction L with
  | nil => exact h
  | cons d L ih =>
    exact ((ContinuousLinearMap.apply ℂ E (E:=Links n)).analyticAt_bilinear _).comp₂
      (direction_analytic d Z) ih.fderiv

theorem jet_linear (T : E →L[ℂ] G) {Z : Links n} {F : Links n → E} (h : AnalyticAt ℂ F Z)
    (L : List (Mark n)) : jet L (fun W => T (F W)) Z = T (jet L F Z) := by
  induction L generalizing Z with
  | nil => rfl
  | cons d L ih =>
    have he : jet L (fun W => T (F W)) =ᶠ[𝓝 Z] T ∘ jet L F := by
      filter_upwards [h.eventually_analyticAt] with W hw
      exact ih hw
    rw [jet,jet,he.fderiv_eq]
    rw [(T.hasFDerivAt.comp Z (analytic_jet h L).differentiableAt.hasFDerivAt).fderiv]
    rfl

end XuGap.Su2Construction.Weighted
end
