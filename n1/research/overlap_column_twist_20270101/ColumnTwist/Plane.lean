import ColumnTwist.Flat

/-! One transverse two-dimensional block. Both arguments lie in their prescribed unprojected spin spaces. The occupied line is their sum and the reference is the plus coordinate. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix Matrix.L2OpNorm
open TwistedVacuum
namespace ColumnTwist

def X₂ : Mat Bool := fun _ _ => 1
def P₂ : Mat Bool := fun _ _ => 1/2
def unit₂ (b : Bool) : Bool → ℂ := fun i => if i = b then 1 else 0

theorem P₂_sq : P₂ * P₂ = P₂ := by
  ext i j
  norm_num [Matrix.mul_apply,P₂,Fintype.sum_bool]

theorem P₂_star : P₂ᴴ = P₂ := by
  ext i j
  simp [P₂]

theorem same_plane : Set.range (graph id X₂).mulVec = Set.range P₂.mulVec := by
  have e : graph id X₂ * P₂ = P₂ := by
    ext i j
    cases i <;> norm_num [Matrix.mul_apply,P₂,X₂,graph,Fintype.sum_bool]
  have f : P₂ * graph id X₂ = graph id X₂ := by
    ext i j
    cases i <;> cases j <;> norm_num [Matrix.mul_apply,P₂,X₂,graph,Fintype.sum_bool]
  apply Set.Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,(Matrix.mulVec_mulVec _ _ _).trans (congrArg (fun M : Mat Bool => M *ᵥ x) f)⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,(Matrix.mulVec_mulVec _ _ _).trans (congrArg (fun M : Mat Bool => M *ᵥ x) e)⟩

theorem raw_plane :
    unit₂ false ⬝ᵥ graph id X₂ *ᵥ unit₂ true = 1 := by
  norm_num [dotProduct,Matrix.mulVec,unit₂,X₂,graph,Fintype.sum_bool]

theorem regular_plane :
    unit₂ false ⬝ᵥ (graph id X₂ - P₂) *ᵥ unit₂ true = 1/2 := by
  norm_num [dotProduct,Matrix.mulVec,unit₂,X₂,graph,P₂,Fintype.sum_bool]

end ColumnTwist

#print axioms ColumnTwist.P₂_sq
#print axioms ColumnTwist.P₂_star
#print axioms ColumnTwist.same_plane
#print axioms ColumnTwist.raw_plane
#print axioms ColumnTwist.regular_plane
