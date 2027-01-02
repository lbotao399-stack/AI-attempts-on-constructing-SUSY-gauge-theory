import WeightedTree.Majorana

/-! Transform all ordered slots by the same color rotation. The alternating left-source sign and the empty Pfaffian use the original formulas. -/
namespace XuGap.WeightedTree
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open B7ActualOldPhysicalConjugation B7ActualOldPhysicalColorGauge
open MeasureTheory
open scoped Matrix
variable {n : ℕ} [NeZero n] (g : Site n → SU2) (U : Config n) (β m : ℝ)

variable (k : ℕ) (f : Fin k → Slot n → ℂ)

theorem word :
    fieldWord (PatchGap.gauge g U) m k (fun i => groupMatrix n 4 g *ᵥ f i) = fieldWord U m k f := by
  rw [fieldWord,fieldWord,majorana g U m]
  exact actualPhysicalWordGauge n k g _ f

theorem left :
    leftSourceCoefficient (PatchGap.gauge g U) m k (fun i => groupMatrix n 4 g *ᵥ f i) =
      leftSourceCoefficient U m k f := by
  rw [leftSourceCoefficient,leftSourceCoefficient,word]

theorem pfaffian :
    vacuum (PatchGap.gauge g U) m = vacuum U m := by
  let u : Fin 0 → Slot n → ℂ := fun j => Fin.elim0 j
  have e : (fun i => groupMatrix n 4 g *ᵥ u i) = u := funext fun i => Fin.elim0 i
  have a := word g U m 0 u
  rw [e] at a
  exact (fieldWord_empty _ _).symm.trans (a.trans (fieldWord_empty _ _))

end
end XuGap.WeightedTree
#print axioms XuGap.WeightedTree.word
#print axioms XuGap.WeightedTree.left
#print axioms XuGap.WeightedTree.pfaffian
