import TargetReconstruction.Statements.NullFromLower
import TargetReconstruction.AlgebraFromLower.Side
import TargetReconstruction.AlgebraFromLower.CalcA

/-!
# The proof of `NullFromLower`

The first half is the induction of `SideNode` for one fixed label, the second one is `A_Calc.isNull`. `Approximated` is a hypothesis; it has no proof here. The proof uses no forward cone, no rotation and no vacuum energy.
-/

namespace TargetReconstruction
open Paper Lower.Passage LowerAlgebra

theorem nullFromLower : NullFromLower := by
  intro V _ _ o W p S P L M approx v van
  have all (n : ℕ) : ∀ (a b : Word V) (f : Test), count M (a ++ b) = n →
      Disjoined (a ++ (v,f) :: b) → W (a ++ (v,f) :: b) = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a b f eq h
      by_cases hl : LabelsIn M (a ++ b)
      · exact van a b f hl h
      · exact A_Small.replaceSide approx (v,f) a b h hl
          (fun a b lt => ih _ (lt.trans_eq eq) a b f rfl)
  have g := pointsFromWords V o W p S P L
  exact ⟨fun u u' f _ h => all _ u u' f rfl h,
    A_Calc.isNull ⟨g.1, g.2⟩ v fun u u' f h => all _ u u' f rfl h⟩

end TargetReconstruction
