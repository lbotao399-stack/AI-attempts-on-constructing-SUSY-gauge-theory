import Su2Weighted.AllOrders

/-! Uniform operator and trace-ideal bounds for every nonempty ordered word, proved against arbitrary test operators on the full slot spaces. -/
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

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {U : Config n} {F : Links n → Matrix I J ℂ} {R K : ℝ}

theorem trace_orders (hr : 0 < R) (hu : R ≤ 1) (hk : 0 ≤ K)
    (hf : ∀ Z, ‖Z-actual U‖ ≤ R → AnalyticAt ℂ F Z)
    (hv : ∀ e W Z, Except e W Z → ‖W-actual U‖ ≤ R → ‖Z-actual U‖ ≤ R →
      TraceBound (F W - F Z) (K*‖W-Z‖))
    (L : List (Mark n)) (hl : L ≠ []) :
    TraceBound (jet L F (actual U)) (K*loss R L) := by
  refine ⟨at_center hr hu hk hf (fun e W Z he hw hz => (hv _ _ _ he hw hz).1) L hl,?_⟩
  intro T
  let P := (trace_pair T).toContinuousLinearMap
  have hh : ∀ Z, ‖Z-actual U‖ ≤ R → AnalyticAt ℂ (fun W => P (F W)) Z :=
    fun Z hz => (P.analyticAt _).comp (hf Z hz)
  have hb := at_center hr hu (mul_nonneg hk (norm_nonneg T)) hh (by
    intro e W Z he hw hz
    rw [← map_sub]
    exact ((hv _ _ _ he hw hz).2 T).trans_eq (by ring)) L hl
  rw [jet_linear _ (hf (actual U) (by simpa using hr.le)) L] at hb
  exact hb.trans_eq (by ring)

def Response (U : Config n) (R K : ℝ) (f : I → ℝ) (g : J → ℝ)
    (F : Links n → Matrix I J ℂ) : Prop :=
  ∀ L : List (Mark n), L ≠ [] → TraceBound (weight f g (jet L F (actual U))) (K * loss R L)

theorem response (hr : 0 < R) (hu : R ≤ 1) (hk : 0 ≤ K) (f : I → ℝ) (g : J → ℝ)
    (hf : ∀ Z, ‖Z-actual U‖ ≤ R → AnalyticAt ℂ F Z)
    (hv : ∀ e W Z, Except e W Z → ‖W-actual U‖ ≤ R → ‖Z-actual U‖ ≤ R →
      TraceBound (weight f g (F W) - weight f g (F Z)) (K*‖W-Z‖)) :
    Response U R K f g F := by
  intro L hl
  have h := trace_orders hr hu hk (F:=fun Z => weight f g (F Z))
    (fun Z hz => analytic_linear _ (hf Z hz)) hv L hl
  have he := jet_linear (weight f g).toContinuousLinearMap
    (hf (actual U) (by simpa using hr.le)) L
  exact (congrArg (fun A => TraceBound A (K*loss R L)) he).mp h

end XuGap.Su2Construction.Weighted
end
