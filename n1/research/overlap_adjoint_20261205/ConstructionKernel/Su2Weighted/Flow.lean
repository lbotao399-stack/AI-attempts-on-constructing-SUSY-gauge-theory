import Su2Weighted.Rotation
import Su2Weighted.TraceOrders

/-! Explicit existence of the ordered derivatives of the original functions. The same word acts on the original fields and on their holomorphic extensions. -/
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {U : Config n} {F : Links n → E} {A : Config n → E}

theorem original_derivative (h : AnalyticAt ℂ F (actual U)) (he : ∀ V, F (actual V) = A V)
    (d : Rotation n) (L : List (Rotation n)) :
    HasDerivAt (fun t => original L A (d.path.flow.move t U)) (original (d::L) A U) 0 := by
  rw [← funext he,original_eq h,List.map_cons,jet]
  have hc := (analytic_jet h (L.map tangent)).differentiableAt.hasFDerivAt.restrictScalars ℝ
  have hd := hc.comp_hasDerivAt_of_eq (0:ℝ) (at_field d U) (by rw [d.path.flow.zero])
  apply hd.congr_of_eventuallyEq
  have ht : Tendsto (fun t => actual (d.path.flow.move t U)) (𝓝 0) (𝓝 (actual U)) := by
    simpa only [ContinuousAt,d.path.flow.zero] using (at_field d U).continuousAt
  filter_upwards [ht.eventually h.eventually_analyticAt] with t hh
  exact original_eq hh _

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def Physical (U : Config n) (R K : ℝ) (f : I → ℝ) (g : J → ℝ)
    (A : Config n → Matrix I J ℂ) : Prop :=
  (∀ d : Rotation n, ∀ L : List (Rotation n),
    HasDerivAt (fun t => original L A (d.path.flow.move t U)) (original (d::L) A U) 0) ∧
  ∀ L : List (Rotation n), L ≠ [] →
    TraceBound (weight f g (original L A U)) (K * loss R (L.map tangent))

theorem physical_of_chart {F : Links n → Matrix I J ℂ} {A : Config n → Matrix I J ℂ}
    {R K : ℝ} {f : I → ℝ} {g : J → ℝ}
    (h : AnalyticAt ℂ F (actual U)) (he : ∀ V, F (actual V) = A V)
    (hb : Response U R K f g F) : Physical U R K f g A := by
  refine ⟨original_derivative h he,?_⟩
  intro L hl
  rw [← funext he,original_eq h]
  exact hb _ (by simpa using hl)

theorem typed_response {F : Links n → Matrix I J ℂ} {A : Config n → Matrix I J ℂ}
    {R K : ℝ} (f : I → ℝ) (g : J → ℝ)
    (hr : 0 < R) (hu : R ≤ 1) (hk : 0 ≤ K) (he : ∀ V, F (actual V) = A V)
    (hf : ∀ Z, ‖Z-actual U‖ ≤ R → AnalyticAt ℂ F Z)
    (hv : ∀ e W Z, Except e W Z → ‖W-actual U‖ ≤ R → ‖Z-actual U‖ ≤ R →
      TraceBound (weight f g (F W) - weight f g (F Z)) (K*‖W-Z‖)) :
    Physical U R K f g A :=
  physical_of_chart (hf (actual U) (by simpa using hr.le)) he (response hr hu hk _ _ hf hv)

end XuGap.Su2Construction.Weighted
end
