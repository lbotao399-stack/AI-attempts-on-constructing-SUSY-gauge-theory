import D4Bridge.MarginalRows
import ScatterGauge

/-! Read one endpoint on the microscopic lattice with the other endpoint inside a common profile. Both arms retain the twisted gauge density. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open XuGap.MagneticGrid XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Config Site linkMeasure)
open XuGap.MagneticMixedDerivatives947 (MagCoord)

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {S : MagneticScales} {b : Micro S}
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
variable {f g : MagCoord → ℝ}

def endpointDensity (b : Micro S) (f h : MagCoord → ℝ) (U : Config b.side) : ℝ :=
  twistedGauge b.β U * profileRow (siteWeight U) (fun i => f (unitSite i))
    (fun i => h (unitSite i))

theorem endpoint_sum (b : Micro S) (f h : MagCoord → ℝ) (U : Config b.side) :
    endpointDensity b f h U =
      ∑ i, ∑ j, (f (unitSite i.1) * h (unitSite j.1)) * (pairCell b i j).density U := by
  rw [endpointDensity,profile_row_eq,siteForm,
    sum_sites U (fun i j => f (unitSite i) * h (unitSite j)),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ (f (unitSite i.1) * h (unitSite j.1)) _

theorem endpoint_integrable (b : Micro S) (f h : MagCoord → ℝ) :
    Integrable (endpointDensity b f h) (linkMeasure b.side) := by
  rw [show endpointDensity b f h = _ from funext (endpoint_sum b f h)]
  exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
    (density_integrable (pairCell b i j)).const_mul _

theorem endpoint_normalization (e : Even b.side) (u : Continuous f) (v : Continuous g) :
    (normalizedMass b f g).re =
      b.mass^2 * (∫ U, endpointDensity b f g U ∂linkMeasure b.side) / b.vac.integral := by
  rw [paired_read e u v,Complex.ofReal_re]
  simp_rw [endpoint_sum]
  rw [integrate_cells b (fun i j => f (unitSite i.1) * g (unitSite j.1))]
  rfl

#print axioms XuGap.NativeSchwartz.endpointDensity
#print axioms XuGap.NativeSchwartz.endpoint_sum
#print axioms XuGap.NativeSchwartz.endpoint_integrable
#print axioms XuGap.NativeSchwartz.endpoint_normalization
end XuGap.NativeSchwartz
