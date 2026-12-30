import ParityRank.Remove

/-! Reserve the two old constraint ranges and any proposed approximation in the measured outputs. -/
noncomputable section
namespace ParityRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset PairObserver
open scoped Matrix.L2OpNorm InnerProductSpace
variable {α ι : Type} [Fintype α] [Fintype ι]
open Module
variable [DecidableEq α] [DecidableEq ι]

def space (A B : Matrix α ι ℂ) (W : Matrix α α ℂ) : Submodule ℂ (vec α) :=
  LinearMap.range (toEuclideanLin A) ⊔ LinearMap.range (toEuclideanLin B) ⊔
    LinearMap.range (toEuclideanLin W)

theorem cost (A B : Matrix α ι ℂ) (W : Matrix α α ℂ) :
    finrank ℂ ↥(space A B W) ≤ A.rank + B.rank + W.rank := by
  rw [space,← VacuumRank.image_size,← VacuumRank.image_size,← VacuumRank.image_size]
  exact (join_cost _ _).trans (Nat.add_le_add (join_cost _ _) le_rfl)

theorem common_projection (F G : Matrix α ι ℂ) (K T : Matrix ι ι ℂ)
    (W : Matrix α α ℂ) :
    ∃ P : Matrix α α ℂ, Pᴴ = P ∧ P * P = P ∧ ‖P‖ ≤ 1 ∧
      P * W = 0 ∧ P * (F*K) = P * (F*T) ∧ P * (G*K) = P * (G*T) ∧
      size (1-P) ≤ ((2*(K-T).rank + W.rank : ℕ) : ℝ) := by
  let A := F * (K-T)
  let B := G * (K-T)
  let S := space A B W
  refine ⟨reject S, reject_self S, reject_twice S, reject_small S, reject_on S le_sup_right,
    ?_, ?_, ?_⟩
  · rw [← sub_eq_zero,← Matrix.mul_sub,← Matrix.mul_sub]
    exact reject_on S (le_sup_left.trans le_sup_left)
  · rw [← sub_eq_zero,← Matrix.mul_sub,← Matrix.mul_sub]
    exact reject_on S (le_sup_right.trans le_sup_left)
  · rw [reject_size, Nat.cast_le, two_mul]
    exact (cost A B W).trans (Nat.add_le_add (Nat.add_le_add
      (Matrix.rank_mul_le_right _ _) (Matrix.rank_mul_le_right _ _)) le_rfl)

#print axioms ParityRank.space
#print axioms ParityRank.cost
#print axioms ParityRank.common_projection

end ParityRank
end
