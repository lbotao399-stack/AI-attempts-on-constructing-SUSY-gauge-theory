import SparseRunning.Linear

/-! The two legs act on different coordinates by the very same matrix. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeDag LatticeDag.Flow

namespace SparseRunning

abbrev Col (d : ℕ) := Fin d → ℂ
abbrev Table (d : ℕ) := Fin d × Fin d → ℂ

variable {d : ℕ} (m : Fin d → Fin d → ℂ)

def row : Col d →L[ℂ] Col d := LinearMap.toContinuousLinearMap
  { toFun := fun x i => ∑ k, m i k * x k
    map_add' := by intros; funext i; simp [mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro a x
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring }

def left : Table d →L[ℂ] Table d := LinearMap.toContinuousLinearMap
  { toFun := fun x p => row m (fun k => x (k,p.2)) p.1
    map_add' := by
      intro x y
      funext p
      exact congrFun (map_add (row m) (fun k => x (k,p.2)) (fun k => y (k,p.2))) p.1
    map_smul' := by
      intro a x
      funext p
      exact congrFun (map_smul (row m) a (fun k => x (k,p.2))) p.1 }

def right : Table d →L[ℂ] Table d := LinearMap.toContinuousLinearMap
  { toFun := fun x p => row m (fun k => x (p.1,k)) p.2
    map_add' := by
      intro x y
      funext p
      exact congrFun (map_add (row m) (fun k => x (p.1,k)) (fun k => y (p.1,k))) p.2
    map_smul' := by
      intro a x
      funext p
      exact congrFun (map_smul (row m) a (fun k => x (p.1,k))) p.2 }

theorem separate : Commute (left m) (right m) := by
  show left m * right m = right m * left m
  ext x p
  change (∑ i, m p.1 i * ∑ j, m p.2 j * x (i,j)) =
    ∑ j, m p.2 j * ∑ i, m p.1 i * x (i,j)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end SparseRunning

#print axioms SparseRunning.separate
