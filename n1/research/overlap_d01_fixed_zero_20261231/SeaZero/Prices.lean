import SeaZero.Transport
import SeaZero.Recombine

/-! The signed interpolation is nonnegative on every Borel event by the independent positive grid limit. -/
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
variable (r : FixedRegulator)

def nodes (i : Fin (depth r + 1)) : Measure ℝ := law (stage r i.val)

def price (i : Fin (depth r + 1)) : ℝ := (coordinate r i 0).re

def endpoint : Measure ℝ := recombine (nodes r) (price r)

theorem nodes_finite (i : Fin (depth r + 1)) : IsFiniteMeasure (nodes r i) :=
  finite_law (stage_rho r i.val)

theorem endpoint_finite : IsFiniteMeasure (endpoint r) := by
  haveI := nodes_finite r
  exact recombine_finite _ _

theorem law_quadrature {v : ℝ → ℂ} (hv : Measurable v) (bv : ∀ c, ‖v c‖ ≤ 1) :
    Tendsto (fun j => ∫ c, v c ∂law (stage r j)) atTop
      (𝓝 (∑ i, (price r i : ℂ) * ∫ c, v c ∂nodes r i)) := by
  have t := hit_limit r (0,0,0,0) 0 0 0 hv bv
  rw [hit_formula r _ _ _ _ hv bv] at t
  simp_rw [price,nodes,coordinate_real]
  exact t

theorem event_quadrature {E : Set ℝ} (he : MeasurableSet E) :
    Tendsto (fun j => (law (stage r j)).real E) atTop
      (𝓝 (∑ i, price r i * (nodes r i).real E)) := by
  have h := law_quadrature r (select_meas he) (select_bdd E)
  simp_rw [SeaFilter.select,indicator_value _ he,← Complex.ofReal_mul,← Complex.ofReal_sum] at h
  exact (Complex.continuous_re.tendsto _).comp h

theorem prices_ordered : part (nodes r) (-price r) ≤ part (nodes r) (price r) := by
  haveI := nodes_finite r
  apply part_le_of_events
  intro E he
  exact ge_of_tendsto' (event_quadrature r he) (fun _ => measureReal_nonneg)

theorem endpoint_integral {v : ℝ → ℂ} (hv : Measurable v) (bv : ∀ c, ‖v c‖ ≤ 1) :
    (∫ c, v c ∂endpoint r) = ∑ i, (price r i : ℂ) * ∫ c, v c ∂nodes r i := by
  haveI := nodes_finite r
  exact recombine_value _ _ (prices_ordered r) hv bv

#print axioms XuGap.SeaZero.nodes
#print axioms XuGap.SeaZero.price
#print axioms XuGap.SeaZero.endpoint
#print axioms XuGap.SeaZero.nodes_finite
#print axioms XuGap.SeaZero.endpoint_finite
#print axioms XuGap.SeaZero.law_quadrature
#print axioms XuGap.SeaZero.event_quadrature
#print axioms XuGap.SeaZero.prices_ordered
#print axioms XuGap.SeaZero.endpoint_integral

end XuGap.SeaZero
