import CanonicalBlocks.OffCap
import CanonicalBlocks.Prefix

/-! Prove the starting contraction at every ordered pair. Only the continued inherited list needs a correction before reducing the canonical comparison letters. -/
namespace XuGap.CanonicalBlocks
noncomputable section
open scoped BigOperators
open PhysicalKeys
open OriginalActualThreeListArgumentMatrices948 OriginalActualRectangularThreeListContraction948
  OriginalOffcapInheritedThreeListPair948 GroupedPaths
open scoped Matrix
variable {F : Type} [Fintype F] [DecidableEq F]
    (Pplus J Pminus P M : Matrix F F ℂ)
variable (hT : Pplusᵀ = Pplus) (hJ : Jᵀ = -J)
    (hcomm : Pminus * J = J * Pminus) (hcomp : Pminus * Pplus = 0)

include hT hJ hcomm hcomp in
theorem off_cap (i j : ActualSlots F) :
    original Pplus J Pminus P M i j =
      orderedTable Pplus J Pminus P M i j - correctionAt P i j := by
  have a (x y : F) := centered_zero Pplus J Pminus P M hT hJ hcomm hcomp x y
  have b (x y : SignedSlot F) := inherited_contact Pplus J Pminus P M x y
  change (if actualSide i = .comparison ∧ actualSide j = .comparison then _
    else continuedPair actualSide (orderedTable Pplus J Pminus P M) i j) = _
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp [actualSide,correctionAt,continuedPair]
  · linear_combination -(1/2:ℂ) * a i j
  · dsimp only at b
    linear_combination -(1/2:ℂ) * b i j

theorem intact_contact (hp : P.conjTranspose = P) (idp : P*P = P) (i j : ActualSlots F) :
    correctionAt P i j = 0 := by
  rcases i with i | ((i | i) | i) <;> rcases j with j | ((j | j) | j) <;>
    simp [correctionAt,inheritedContact,incomingCAR_intact P hp idp]

include hT hJ hcomm hcomp in
theorem on_cap (hp : P.conjTranspose = P) (idp : P*P = P) :
    original Pplus J Pminus P M = (orderedTable Pplus J Pminus P M : ActualSlots F → ActualSlots F → ℂ) := by
  funext i j
  rw [off_cap Pplus J Pminus P M hT hJ hcomm hcomp,intact_contact P hp idp,sub_zero]

theorem mixed (i j : ActualSlots F) (h : actualSide i ≠ actualSide j) :
    original Pplus J Pminus P M i j = orderedTable Pplus J Pminus P M i j ∧
    physicalPair Pplus J Pminus P M i j = orderedTable Pplus J Pminus P M i j := by
  have m : ¬(actualSide i = .comparison ∧ actualSide j = .comparison) :=
    fun e => h (e.1.trans e.2.symm)
  simp only [original,if_neg m,physicalPair,continuedPair_mixed _ _ _ _ h,orderedTable,and_self]

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.off_cap
#print axioms XuGap.CanonicalBlocks.intact_contact
#print axioms XuGap.CanonicalBlocks.on_cap
#print axioms XuGap.CanonicalBlocks.mixed
