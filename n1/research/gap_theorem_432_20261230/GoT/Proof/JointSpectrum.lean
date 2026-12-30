import GoT.Stmt.BorelCalculus
import GoT.Stmt.CalculusLaws
import GoT.Stmt.JointSpectrum

theorem GoT.Proof.JointSpectrum : GoT.Stmt.BorelCalculus → GoT.Stmt.CalculusLaws → GoT.Stmt.JointSpectrum := by
  intro b h H _ _ _ U s
  obtain ⟨c⟩ := b H U s
  obtain ⟨l, g, k⟩ := h H U c
  exact ⟨{ c with low := l, generator := g, covariant := k }⟩
