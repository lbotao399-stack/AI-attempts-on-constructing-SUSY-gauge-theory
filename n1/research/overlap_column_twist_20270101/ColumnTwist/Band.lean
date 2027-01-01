import ColumnTwist.FermionRow

/-! The graph matrix and the occupied projection refer to the same range. No chirality condition on the projection is used. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix Matrix.L2OpNorm
open TwistedVacuum
namespace ColumnTwist

variable {Q : Type} [Fintype Q] [DecidableEq Q]

theorem graph_ident (M P : Mat Q) (mm : M*M = M) (pp : P*P = P)
    (r : Set.range M.mulVec = Set.range P.mulVec) : P*M = M ∧ M*P = P := by
  constructor
  · apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec]
    obtain ⟨x,e⟩ := (show M *ᵥ Pi.single i (1:ℂ) ∈ Set.range P.mulVec by
      rw [←r]; exact Set.mem_range_self _)
    rw [← e,Matrix.mulVec_mulVec,pp]
  · apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec]
    obtain ⟨x,e⟩ := (show P *ᵥ Pi.single i (1:ℂ) ∈ Set.range M.mulVec by
      rw [r]; exact Set.mem_range_self _)
    rw [← e,Matrix.mulVec_mulVec,mm]

theorem contraction (M P : Mat Q) (h : P*M = M) (k : M*P = P) :
    P * M * (1-P) = M-P := by
  rw [h,mul_sub,mul_one,k]

theorem projected (x y : Q → ℂ) (M P : Mat Q) (h : P*M = M) (k : M*P = P) :
    (y ᵥ* P) ⬝ᵥ M *ᵥ ((1-P) *ᵥ x) = y ⬝ᵥ (M-P) *ᵥ x := by
  rw [← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,contraction M P h k]

theorem reverse_zero (x y : Q → ℂ) (P : Mat Q) (pp : P*P = P) :
    (y ᵥ* P) ⬝ᵥ ((1-P) *ᵥ x) = 0 := by
  rw [← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,mul_sub,mul_one,pp,sub_self,
    Matrix.zero_mulVec,dotProduct_zero]

end ColumnTwist

#print axioms ColumnTwist.graph_ident
#print axioms ColumnTwist.contraction
#print axioms ColumnTwist.projected
#print axioms ColumnTwist.reverse_zero
