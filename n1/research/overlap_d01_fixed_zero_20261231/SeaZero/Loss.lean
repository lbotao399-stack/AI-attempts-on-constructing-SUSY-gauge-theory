import SeaZero.Variation
import SeaZero.Decision

/-! Moving binary decision rules and exact disagreement mass at the undivided endpoint. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaZero

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaEndpoint
variable (r : FixedRegulator) (x : Site r.geometry.n) (i l : Fin 4) (a b : Fin 3)
def lost (q : Test) := (edgeLaw r a b).real {z | q z ≠ polarity a b z}

def errors (m : MeasurableSpace (SU2 × ℝ)) : Set ℝ :=
  {d | ∃ q : Test, Measurable[m] q ∧ binary q ∧ lost r a b q = d}

def optimum (m : MeasurableSpace (SU2 × ℝ)) := (strength r / 2 - available r a b m) / 2

theorem lost_linear :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop, ∀ q : Test, Measurable q →
      |mistakes (stage r j) a b q - lost r a b q| ≤ grid j * K := by
  obtain ⟨K,k,t⟩ := edge_events r a b
  refine ⟨K,k,?_⟩
  filter_upwards [t] with j h q hq
  exact h _ (measurableSet_eq_fun hq (polarity_meas a b)).compl

theorem lost_limit {q : Test} (hq : Measurable[Prod.instMeasurableSpace] q) :
    Tendsto (fun j => mistakes (stage r j) a b q) atTop (𝓝 (lost r a b q)) := by
  obtain ⟨K, _, t⟩ := lost_linear r a b
  have ht : Tendsto (fun j => grid j * K) atTop (𝓝 0) := by simpa using grid_limit.mul_const K
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' ?_ ?_ ht)
  · exact Eventually.of_forall fun _ => norm_nonneg _
  · filter_upwards [t] with j hj
    rw [Real.norm_eq_abs]
    exact hj q hq

theorem binary_value {q : Test} (hq : Measurable[Prod.instMeasurableSpace] q) (bq : binary q) :
    (∫ z, q z * polarity a b z ∂edgeLaw r a b) =
      ((strength r / 2 - 2 * lost r a b q : ℝ) : ℂ) := by
  have t := edge_limit r a b (hq.mul (polarity_meas a b)) (fun z => by
    rw [norm_mul,polarity_unit,mul_one]; exact (binary_unit bq z).le)
  change Tendsto (fun j => evaluate (stage r j) a b q) atTop _ at t
  simp_rw [fun j => evaluate_binary (stage_rho r j) a b hq bq] at t
  exact tendsto_nhds_unique t (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (((strength_limit r).div_const 2).sub ((lost_limit r a b hq).const_mul 2)))

theorem lost_null {q : Test} : lost r a b q = 0 ↔ q =ᵐ[edgeLaw r a b] polarity a b := by
  haveI := edge_finite r a b
  rw [lost,measureReal_eq_zero_iff,Filter.EventuallyEq,ae_iff]

#print axioms XuGap.SeaZero.lost
#print axioms XuGap.SeaZero.errors
#print axioms XuGap.SeaZero.optimum
#print axioms XuGap.SeaZero.lost_linear
#print axioms XuGap.SeaZero.lost_limit
#print axioms XuGap.SeaZero.binary_value
#print axioms XuGap.SeaZero.lost_null

end XuGap.SeaZero
