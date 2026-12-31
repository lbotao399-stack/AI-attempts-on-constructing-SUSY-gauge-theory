import TargetReconstruction.LabelTurns.Nodes
import TargetReconstruction.LabelTurns.Quarter

/-!
# The composition: the nodes give `LabelsFromTurns`
-/

namespace TargetReconstruction.LabelTurns
open TargetReconstruction

theorem compose (h₁ : ReflectNode) (h₂ : SpinStarNode) (h₃ : PlaneNode) (h₄ : GroupNode) (h₅ : DenseNode) : LabelsFromTurns := by
  intro V _ _ o G T S n Q L
  have g := h₅ V o G Q (h₄ V o G (h₃ V o G T S n Q L (h₂ V o G T S n Q (h₁ V o G Q) L)))
  exact ⟨fun p => (g p.1 p.2).1, fun A B A' B' ha hb v => (g A B).2 A' B' ha hb v⟩

end TargetReconstruction.LabelTurns
