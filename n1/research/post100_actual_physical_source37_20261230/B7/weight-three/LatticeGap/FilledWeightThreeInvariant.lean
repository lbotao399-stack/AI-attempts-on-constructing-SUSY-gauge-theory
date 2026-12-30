import LatticeGap.FilledWeightThreeDictionary
import XuGap.ActualU1AdjointAlgebraU01

/-! Gauge invariance and actual dimension of the fixed weight-three
color-singlet Raw dictionary, using the literal U01 adjoint orthogonal matrix. -/
noncomputable section
open scoped BigOperators Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
namespace LatticeGap.FilledWeightThreeInvariant
open FilledWeightThree

theorem adjoint_columns (u : SU2) (b d : Fin 3) :
    (∑ c : Fin 3, (adjColor u c b : ℂ) * (adjColor u c d : ℂ)) =
      if b=d then 1 else 0 := by
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M b d) (adjoint_unitaryL u)
  simpa [adMatrix,Matrix.mul_apply,Matrix.one_apply] using h

def gen (α : Fin 4) (c : Fin 3) : Raw := FreeAlgebra.ι ℂ (.gluino [] α,c)

theorem pair_eq (α β : Fin 4) (c : Fin 3) : pairRaw α β c = gen α c * gen β c := by
  simp [pairRaw,word,gen]

theorem turn_gen (u : SU2) (α : Fin 4) (c : Fin 3) :
    turn u (gen α c) = ∑ b : Fin 3, (adjColor u c b : ℂ) • gen α b := by
  simp [turn,gen]

theorem singlet_invariant (u : SU2) (α β : Fin 4) :
    turn u (singletRaw α β) = singletRaw α β := by
  simp only [singletRaw,map_sum,pair_eq,map_mul,turn_gen]
  simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ y : Fin 3, ∑ b : Fin 3,
        (∑ x : Fin 3, (adjColor u x y : ℂ) * (adjColor u x b : ℂ)) •
          (gen α b * gen β y) := by
      apply Finset.sum_congr rfl
      intro y _
      simp only [Finset.smul_sum,smul_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_smul]
    _ = _ := by
      simp [adjoint_columns,ite_smul,eq_comm]

/-- Every individual actual ordered pair has exactly engineering weight 3. -/
theorem pairRaw_mem (α β : Fin 4) (c : Fin 3) : pairRaw α β c ∈ rawDim 6 := by
  apply Submodule.subset_span
  refine ⟨[(.gluino [] α,c),(.gluino [] β,c)],?_,?_,rfl⟩
  · simp
  · norm_num [wordWeight,Letter.weight]

/-- The literal color-singlet weight-three stencil lies in the draft's
invariant dimension subspace, not merely in a numerical same-size carrier. -/
theorem singlet_mem_polyDim (α β : Fin 4) : singletRaw α β ∈ polyDim 6 := by
  refine ⟨?_,fun u => singlet_invariant u α β⟩
  unfold singletRaw
  exact Submodule.sum_mem _ (fun c _ => pairRaw_mem α β c)

theorem selectedRaw_mem_polyDim (z : PairIndex → ℂ) : selectedRaw z ∈ polyDim 6 := by
  unfold selectedRaw
  exact Submodule.sum_mem _ (fun p _ => Submodule.smul_mem _ _ (singlet_mem_polyDim p.val.1 p.val.2))

#print axioms adjoint_columns
#print axioms pair_eq
#print axioms turn_gen
#print axioms singlet_invariant
#print axioms pairRaw_mem
#print axioms singlet_mem_polyDim
#print axioms selectedRaw_mem_polyDim
end LatticeGap.FilledWeightThreeInvariant
end
