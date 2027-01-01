import ChargeLimit.Bulk.Nodes
import ChargeLimit.Periodic.Slot

/-! The complex hopping increments are block permutations. Their operator norm only sees the largest local entry. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Matrix
open VectorLoop.FiniteDet (slot)
open VectorLoop.WindowBound (slot_bound)
open ComplexLink (Patch block)
open Chart.Coordinates (vector vector_bound)
variable {N : ℕ+} {cut : Lattice N} {A : Tree.Links N} {z : ℂ}
  {P : Patch} {u r : ℝ} {F G H : FieldOp N}

abbrev Fiber := Fin 4 × Fin 3

def localMatrix (W : ComplexLink.Color) : Matrix Fiber Fiber ℂ :=
  of fun i j => if i.1 = j.1 then W i.2 j.2 else 0

lemma place_eq (σ : Equiv.Perm (Lattice N)) (W : Lattice N → ComplexLink.Color) :
    ComplexLink.place σ W =
      slot σ.symm (fun y => localMatrix (W (σ.symm y))) := by
  ext p q
  simp only [ComplexLink.place,slot,localMatrix,of_apply,Equiv.eq_symm_apply]
  by_cases h : σ p.1 = q.1
  · rw [← h,Equiv.symm_apply_apply]
    simp
  simp [h]

lemma place_norm (σ : Equiv.Perm (Lattice N)) {W : Lattice N → ComplexLink.Color}
    (hu : 0 ≤ u) (h : ∀ x i j, ‖W x i j‖ ≤ u) :
    ‖ComplexLink.place σ W‖ ≤ 144 * u := by
  rw [place_eq]
  have hl (x : Lattice N) (i j : Fiber) :
      ‖localMatrix (W (σ.symm x)) i j‖ ≤ u := by
    rw [localMatrix,of_apply]
    split
    · exact h _ _ _
    rwa [norm_zero]
  refine (slot_bound σ.symm hu hl).trans_eq ?_
  norm_num [Fiber]
  ring

end ChargeLimit.Bulk
