import ThermalWords.Evolution

/-! Moving an entire multiplet through the exponential, without diagonalizing the CAR space. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function NormedSpace
open TwistedVacuum
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
variable {I : Type} [Fintype I] [DecidableEq I] (H : Matrix I I ℂ) (x : I → A)

theorem entry_flow (i j : I) (t : ℝ) :
    HasDerivAt (fun u => flow H u i j) ((flow H t * H) i j) t := by
  let f := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
  exact f.hasFDerivAt.comp_hasDerivAt t (flow_derive H t)

omit [CompleteSpace A] in
theorem rows_flow (i : I) (t : ℝ) :
    HasDerivAt (fun u => rows (flow H u) x i) (rows (flow H t * H) x i) t := by
  unfold rows
  exact HasDerivAt.sum (fun j _ => (entry_flow H i j t).smul_const (x j))

theorem row_transport {B : A} (e : ∀ i, x i * B - B * x i = rows H x i) (i : I) (t : ℝ) :
    x i * flow B t = flow B t * rows (flow H t) x i := by
  have h (u : ℝ) : HasDerivAt (fun z => rows (flow H z) x i)
      (rows (flow H u) x i * B - B * rows (flow H u) x i) u := by
    convert rows_flow H x i u using 1
    rw [rows_mul]
    have q : rows H x = (fun j => x j * B - B * x j) := funext fun j => (e j).symm
    rw [q]
    simp [rows,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
      smul_sub,Finset.sum_sub_distrib]
  simpa only [flow_zero,rows_one] using move_flow B _ h t

#print axioms ThermalWords.entry_flow
#print axioms ThermalWords.rows_flow
#print axioms ThermalWords.row_transport

end ThermalWords
end
