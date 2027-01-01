import ActualChronologicalPhysicalHeldChart432

/-! Same actual physical centered completion on nested used-coordinate
subsets. A local vertex restriction of the ONE component z uses
the existing full component completion as its outside values;
it does not introduce a second local Gaussian draw. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
variable {I:Type}[Fintype I][DecidableEq I]

def actualHeldRestriction432(U V:Finset I)(h:U⊆V)(z:V→ℝ):U→ℝ:=
  fun i=>z ⟨i.val,h i.property⟩

theorem actualHeldCompletionNested432(U V:Finset I)(h:U⊆V)
    (z:V→ℝ)(unused:I→ℝ):
    actualHeldCompletion U (actualHeldRestriction432 U V h z)
      (actualHeldCompletion V z unused)=actualHeldCompletion V z unused:=by
  funext i
  by_cases hi:i∈U
  · simp [actualHeldCompletion,actualHeldRestriction432,hi,h hi]
  · simp [actualHeldCompletion,hi]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHeldCompletionNested432

