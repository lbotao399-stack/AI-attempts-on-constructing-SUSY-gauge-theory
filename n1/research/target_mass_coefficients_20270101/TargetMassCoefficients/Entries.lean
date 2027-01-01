import TargetMassCoefficients.Susceptibility

/-! Unintegrated ordered pairs and the right Grassmann derivative. All weights may be singular. -/

namespace TargetMassCoefficients
open Polynomial MeasureTheory Filter Paper
open scoped ComplexOrder Matrix.Norms.L2Operator Topology
noncomputable section
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The two slots are distinct coordinates before evaluation, with diagonal included. -/
def slots (f : Grass ι →ₗ[ℂ] ℂ) (x : Grass ι) : Matrix ι ι ℂ :=
  Matrix.of fun i j => f (x * (gen i * gen j))

theorem row_charge (A : Matrix ι ι ℂ) (ha : Aᵀ = -A) (i : ι) :
    slopeForm A i = -∑ k, A i k • (gen k : Grass ι) := by
  unfold slopeForm
  rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : A k i = -A i k := congrFun (congrFun ha i) k
  rw [e, smul_smul, ← neg_smul]
  congr 1
  ring

theorem row_sum (A : Matrix ι ι ℂ) (ha : Aᵀ = -A) (f : Grass ι →ₗ[ℂ] ℂ)
    (x : Grass ι) (i j : ι) :
    f (x * slopeForm A i * gen j) = -(A * slots f x) i j := by
  rw [row_charge A ha, mul_neg, neg_mul, map_neg, Finset.mul_sum, Finset.sum_mul, map_sum,
    Matrix.mul_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, mul_assoc]
  rfl

theorem charge_trace (H : Matrix ι ι ℂ) (hh : Hᵀ = -H) (f : Grass ι →ₗ[ℂ] ℂ)
    (x : Grass ι) :
    trace (H * slots f x) = -2 * f (x * form H) := by
  have a : trace (H * slots f x) =
      -∑ i, ∑ j, H i j * f (x * (gen i * gen j)) := by
    rw [Matrix.trace_mul_comm, trace, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [diag_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : H j i = -H i j := congrFun (congrFun hh i) j
    rw [e, mul_neg, mul_comm]
    rfl
  rw [a, form]
  simp only [mul_smul_comm, Finset.mul_sum, map_smul, map_sum, smul_eq_mul]
  ring_nf
  simp only [Finset.sum_neg_distrib]

end
end TargetMassCoefficients

#print axioms TargetMassCoefficients.slots
#print axioms TargetMassCoefficients.row_charge
#print axioms TargetMassCoefficients.row_sum
#print axioms TargetMassCoefficients.charge_trace
