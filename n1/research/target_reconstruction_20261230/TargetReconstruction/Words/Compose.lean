import TargetReconstruction.Words.Nodes

/-!
# The composition: the nodes give `PointsFromWords`
-/

namespace TargetReconstruction.Words
open TargetReconstruction TargetReconstruction.Periodic

theorem compose (h₁ : LawNode) (h₂ : ShellNode) (h₃ : DecayNode) (h₄ : RebuildNode) (h₅ : LocalNode) (h₆ : AssembleNode) (s : SplitNode) : PointsFromWords := by
  intro V _ _ o W d S P L
  obtain ⟨l, ℓ, hℓ, b⟩ := h₁ V o W d S P L.limit
  exact h₆ s V W l (h₅ h₃ h₄ V W l (h₂ V W ℓ hℓ l b L.momentum))

end TargetReconstruction.Words
