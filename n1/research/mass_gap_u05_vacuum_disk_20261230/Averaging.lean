import SeaDisk.Table
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! A finite interpolation identity commutes with integration at complex arguments under real-node integrability alone. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped BigOperators
open Polynomial
variable {P Q : ℂ[X]} {z y : ℂ} {d k j : ℕ} {r b : ℝ}
open MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℂ[X]}

def averaged (d : ℕ) (μ : Measure Ω) (f : Ω → ℂ[X]) :=
  table d (fun j => ∫ U, (f U).eval (j:ℂ) ∂μ)

theorem averaged_degree (d : ℕ) (μ : Measure Ω) (f : Ω → ℂ[X]) :
    (averaged d μ f).natDegree ≤ d := table_degree _ _

theorem complex_integrable (h : ∀ U, (f U).natDegree ≤ d)
    (e : ∀ j : ℕ, Integrable (fun U => (f U).eval (j:ℂ)) μ) (z : ℂ) :
    Integrable (fun U => (f U).eval z) μ := by
  simp_rw [by_values (h _) z]
  exact integrable_finset_sum _ fun j _ => (e j).mul_const _

theorem complex_integral (h : ∀ U, (f U).natDegree ≤ d)
    (e : ∀ j : ℕ, Integrable (fun U => (f U).eval (j:ℂ)) μ) (z : ℂ) :
    (averaged d μ f).eval z = ∫ U, (f U).eval z ∂μ := by
  rw [averaged,table_value]
  simp_rw [by_values (h _) z]
  rw [integral_finset_sum _ (fun j _ => (e j).mul_const (cardinal d j z))]
  simp only [integral_mul_const]

#print axioms SeaDisk.averaged
#print axioms SeaDisk.averaged_degree
#print axioms SeaDisk.complex_integrable
#print axioms SeaDisk.complex_integral

end SeaDisk
end
