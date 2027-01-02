import ActualOldNativeAnnularSameBorelDQAllColors432
import ActualOldNativeLiteralCenteredT0432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
noncomputable section
variable (step:ActualOrdinaryHistoryStep)
/-- One true T0 root and member roster, fixed L,J before period and
before the all-H order choice. Original local DQ comparison for every
physical output color, same chosen Borel frame. -/
theorem actualOldNativeLiteralT0NoiseDQConstants432:
    ∃r C:ℝ,0<r∧0≤C∧∀k:Fin 3,
      actualOldNativeAnnularSameBorelDQPricePredicate432 (step:=step)
        (actualOldNativeT0Root432 step.L step.J)
        (actualOldNativeT0Member432 step.L step.J)
        (step.L+8*actualOldNativeT0Radius432 step.L step.J) k r C:=
  actualOldNativeAnnularSameBorelDQAllColors432 (step:=step)
    (actualOldNativeT0Root432 step.L step.J) (actualOldNativeT0Member432 step.L step.J)
    (step.L+8*actualOldNativeT0Radius432 step.L step.J)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeLiteralT0NoiseDQConstants432
