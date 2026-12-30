import CanonicalBlocks.PhysicalCAR

/-! The raw centered list has zero contact under the spin identities. The inherited list has its full off-cap correction. The unreduced canonical comparison list stays ordered. -/
namespace XuGap.CanonicalBlocks
noncomputable section
open scoped BigOperators
open PhysicalKeys
open OriginalActualThreeListArgumentMatrices948 OriginalActualRectangularThreeListContraction948
  OriginalOffcapInheritedThreeListPair948 GroupedPaths
open scoped Matrix
variable {F : Type} [Fintype F] [DecidableEq F]
    (Pplus J Pminus P M : Matrix F F ℂ)

def inheritedContact (P : Matrix F F ℂ) : SignedSlot F → SignedSlot F → ℂ
  | .inr i, .inl j => incomingCAR P i j
  | .inl j, .inr i => incomingCAR P i j
  | _,_ => 0

def correctionAt (P : Matrix F F ℂ) : ActualSlots F → ActualSlots F → ℂ
  | .inr (.inl i),.inr (.inl j) => inheritedContact P i j / 2
  | _,_ => 0

theorem ordered_car (i j : ActualSlots F) :
    orderedTable Pplus J Pminus P M i j + orderedTable Pplus J Pminus P M j i =
      (actualRemoval Pminus P * actualCreation Pplus J P) i j +
        (actualRemoval Pminus P * actualCreation Pplus J P) j i :=
  congrArg (fun a : Matrix (ActualSlots F) (ActualSlots F) ℂ => a i j)
    (rectangular_pair_CAR M (actualCreation Pplus J P) (actualRemoval Pminus P))

theorem inherited_contact (i j : SignedSlot F) :
    let u := Sum.inr (Sum.inl i)
    let v := Sum.inr (Sum.inl j)
    orderedTable Pplus J Pminus P M u v + orderedTable Pplus J Pminus P M v u =
      inheritedContact P i j := by
  intro u v
  rw [ordered_car]
  cases i <;> cases j <;>
    simp [u,v,Matrix.mul_apply,actualRemoval,actualCreation,inheritedRemoval,inheritedCreation,
      inheritedContact,incomingCAR]

variable (hT : Pplusᵀ = Pplus) (hJ : Jᵀ = -J)
    (hcomm : Pminus * J = J * Pminus) (hcomp : Pminus * Pplus = 0)

include hT hJ hcomm hcomp in
theorem centered_zero (i j : F) :
    orderedTable Pplus J Pminus P M (.inl i) (.inl j) +
      orderedTable Pplus J Pminus P M (.inl j) (.inl i) = 0 := by
  rw [ordered_car]
  have e (x y : F) :
      (actualRemoval Pminus P * actualCreation Pplus J P) (.inl x) (.inl y) = 0 := by
    have z := congrArg (fun a : Matrix F F ℂ => a x y)
      (raw_centered_cross_zero Pplus Pminus J hT hJ hcomm hcomp)
    simpa only [actualRemoval,actualCreation,Matrix.mul_apply,Matrix.fromRows_apply_inl,
      Matrix.fromCols_apply_inl,Matrix.zero_apply] using z
  rw [e,e,add_zero]

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.inheritedContact
#print axioms XuGap.CanonicalBlocks.correctionAt
#print axioms XuGap.CanonicalBlocks.ordered_car
#print axioms XuGap.CanonicalBlocks.inherited_contact
#print axioms XuGap.CanonicalBlocks.centered_zero
