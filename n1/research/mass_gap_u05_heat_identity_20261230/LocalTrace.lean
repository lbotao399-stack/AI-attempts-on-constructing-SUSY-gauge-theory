import ThermalWords.PolynomialMatrix
import ThermalWords.ModeBound

/-! The local spin-colour trace is a bounded real functional, including on matrices with no holomorphic dependence on the gauge field. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1PolaritySpectralU01
open TwistedVacuum PairedWords
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open XuGap.ActualU1PolarityConvergenceU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU2GWAlgebra XuGap.ActualU2SpinReality
variable {n : ℕ} [NeZero n] {U : Config n} {β u m : ℝ}
open XuGap.ActualU1SignScalarU01
variable {d k l : ℕ} {x : Site n} {V : Config n} {β' : ℝ}

def atSite (x : Site n) : Op n →ₗ[ℝ] ℝ where
  toFun A := ∑ a : Fin 4 × Fin 3, (A (x,a) (x,a)).re
  map_add' _ _ := by simp only [Matrix.add_apply,Complex.add_re,Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Matrix.smul_apply,Complex.smul_re,RingHom.id_apply,Finset.smul_sum]

omit [NeZero n] in
theorem atSite_bound (x : Site n) (A : Op n) : |atSite x A| ≤ 12 * ‖A‖ := by
  change |∑ a : Fin 4 × Fin 3, (A (x,a) (x,a)).re| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _a : Fin 4 × Fin 3, ‖A‖ := Finset.sum_le_sum fun _ _ =>
      (Complex.abs_re_le_norm _).trans (slot_bound _ _ _)
    _ = _ := by norm_num

omit [NeZero n] in
theorem total_sites (A : Op n) : ∑ x, atSite x A = A.trace.re := by
  rw [Matrix.trace,Complex.re_sum]
  exact (Fintype.sum_prod_type (fun p : Site n × (Fin 4 × Fin 3) => (A p p).re)).symm

theorem polynomial_cell (x : Site n) (U : Config n) (d : ℕ) :
    atSite x (polynomialAbs d (wilsonH U)) = cutCell d x U := by
  simp only [polynomialAbs,map_smul,map_sum,smul_eq_mul]
  rfl

#print axioms ThermalWords.atSite
#print axioms ThermalWords.atSite_bound
#print axioms ThermalWords.total_sites
#print axioms ThermalWords.polynomial_cell

end ThermalWords
end
