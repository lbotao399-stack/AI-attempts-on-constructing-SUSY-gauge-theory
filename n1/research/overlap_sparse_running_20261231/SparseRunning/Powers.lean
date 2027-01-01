import SparseRunning.Lifts

/-! Cayley-Hamilton for the one-leg matrix gives the same annihilator on both sides. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow

namespace SparseRunning

variable {d : ℕ} (m : Fin d → Fin d → ℂ)

theorem lpow (k : ℕ) (x : Table d) (p : Fin d × Fin d) :
    (left m ^ k) x p = (row m ^ k) (fun j => x (j,p.2)) p.1 := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
    change row m (fun j => (left m ^ k) x (j,p.2)) p.1 = _
    simp only [ih]

theorem rpow (k : ℕ) (x : Table d) (p : Fin d × Fin d) :
    (right m ^ k) x p = (row m ^ k) (fun j => x (p.1,j)) p.2 := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
    change row m (fun j => (right m ^ k) x (p.1,j)) p.2 = _
    simp only [ih]

theorem common_poly :
    ∃ c : ℕ → ℂ, (∑ k ∈ Finset.range d, c k • left m ^ k) + left m ^ d = 0 ∧
      (∑ k ∈ Finset.range d, c k • right m ^ k) + right m ^ d = 0 := by
  obtain ⟨p,mon,deg,z⟩ := charpoly_bound (row m)
  have e : p.natDegree = d := by simpa [Col] using deg
  rw [e] at z
  have one : p.coeff d = 1 := e ▸ mon.coeff_natDegree
  refine ⟨p.coeff, ?_, ?_⟩
  · ext x ij
    have t := congrFun (z (fun j => x (j,ij.2))) ij.1
    rw [Finset.sum_range_succ,one,one_smul] at t
    simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.zero_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, Pi.smul_apply, Pi.add_apply, Finset.sum_apply, lpow] using t
  · ext x ij
    have t := congrFun (z (fun j => x (ij.1,j))) ij.2
    rw [Finset.sum_range_succ,one,one_smul] at t
    simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.zero_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, Pi.smul_apply, Pi.add_apply, Finset.sum_apply, rpow] using t

end SparseRunning

#print axioms SparseRunning.lpow
#print axioms SparseRunning.rpow
#print axioms SparseRunning.common_poly
