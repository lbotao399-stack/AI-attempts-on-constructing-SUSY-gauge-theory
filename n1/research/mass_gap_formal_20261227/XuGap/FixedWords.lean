import XuGap.AdjointNames

/-!
# Compact words and the generated domain are invariant under adjoint renaming
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Classical
namespace XuGap
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {R : UnitResolution H} (G : ContinuumFields R ι)


theorem ContinuumFields.fixed_word :
    G.fixedNames.word = G.word := by
  funext xs
  induction xs with
  | nil => rfl
  | cons A xs ih => exact congrArg A.val.act ih

theorem ContinuumFields.fixed_generated :
    G.fixedNames.generated = G.generated := by
  rw [generated,G.fixed_word]
  rfl

theorem ContinuumFields.fixed_cyclic (h : G.cyclic) : G.fixedNames.cyclic := by
  unfold cyclic
  rw [G.fixed_generated]
  exact h

#print axioms XuGap.ContinuumFields.fixed_word
#print axioms XuGap.ContinuumFields.fixed_generated
#print axioms XuGap.ContinuumFields.fixed_cyclic

end XuGap
