import SeaDisk.Averaging
import SeaDisk.Positive
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Interpolation commutes with integration in each coefficient. The nonnegative real cone survives gauge averaging. -/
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
open scoped ComplexOrder
open MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℂ[X]}

def cardinalCoeff (d j k : ℕ) : ℂ :=
  (Lagrange.basis (Finset.range (d+1)) Nat.cast j).coeff k

theorem table_coeff (d : ℕ) (f : ℕ → ℂ) (k : ℕ) :
    (table d f).coeff k = ∑ j ∈ Finset.range (d+1), f j * cardinalCoeff d j k := by
  simp only [table,Lagrange.interpolate_apply,finset_sum_coeff,coeff_C_mul,cardinalCoeff]

theorem by_coeff (h : P.natDegree ≤ d) (k : ℕ) :
    P.coeff k = ∑ j ∈ Finset.range (d+1), P.eval (j:ℂ) * cardinalCoeff d j k := by
  conv_lhs => rw [by_table h,table_coeff]

theorem coefficient_integrable (h : ∀ U, (f U).natDegree ≤ d)
    (e : ∀ j : ℕ, Integrable (fun U => (f U).eval (j:ℂ)) μ) (k : ℕ) :
    Integrable (fun U => (f U).coeff k) μ := by
  simp_rw [by_coeff (h _) k]
  exact integrable_finset_sum _ fun j _ => (e j).mul_const _

theorem coefficient_integral (h : ∀ U, (f U).natDegree ≤ d)
    (e : ∀ j : ℕ, Integrable (fun U => (f U).eval (j:ℂ)) μ) (k : ℕ) :
    (averaged d μ f).coeff k = ∫ U, (f U).coeff k ∂μ := by
  rw [averaged,table_coeff]
  simp_rw [by_coeff (h _) k]
  rw [integral_finset_sum _ (fun j _ => (e j).mul_const (cardinalCoeff d j k))]
  simp only [integral_mul_const]

theorem bright_integral (h : ∀ U, (f U).natDegree ≤ d)
    (e : ∀ j : ℕ, Integrable (fun U => (f U).eval (j:ℂ)) μ)
    (p : ∀ U, Bright (f U)) : Bright (averaged d μ f) := by
  intro k
  rw [coefficient_integral h e]
  have a : (fun U => (f U).coeff k) = (fun U => (‖(f U).coeff k‖:ℂ)) :=
    _root_.funext fun U => axis_norm (p U k)
  rw [a,integral_complex_ofReal]
  exact pos_real (integral_nonneg (fun _ => norm_nonneg _))

#print axioms SeaDisk.cardinalCoeff
#print axioms SeaDisk.table_coeff
#print axioms SeaDisk.by_coeff
#print axioms SeaDisk.coefficient_integrable
#print axioms SeaDisk.coefficient_integral
#print axioms SeaDisk.bright_integral

end SeaDisk
end
