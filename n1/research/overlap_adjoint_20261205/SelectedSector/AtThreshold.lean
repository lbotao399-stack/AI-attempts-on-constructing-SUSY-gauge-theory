import SelectedSector.PhysicalSector

/-! The exact named source's calibrated, pure register and the graph
theorems on that register. Any smaller positive certified threshold
can be used without changing the sector or the stress. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 2200000


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s} {U : Raw S W L}
    {Λ : Type} [MeasurableSpace Λ] {H₀ : Type} [NormedAddCommGroup H₀]
    [InnerProductSpace ℂ H₀] [CompleteSpace H₀] {S₀ : JointSpectrum H₀}
    {F : ContinuumFields S₀.resolution (Bool × W)} {C : Common S₀ F Λ}
variable {ξ : ℂ} {d : ℝ}

def AtThreshold (U : Raw S W L) (C : Common S₀ F Λ) (J : Current Q bar s) (ξ : ℂ) (d : ℝ) : Prop :=
  ∃ (n : Laws J U.fields) (e : Eligible C S U.fields),
    (n.sector e).fields = U.fields ∧ (n.sector e).action = U.A.action ∧
    (n.registry e).scalar (false,s) = point U.fields (false,s) ∧
    (n.registry e).scalar (false,s) ^ 2 = ξ ∧ (n.registry e).scalar (false,s) ≠ 0 ∧
    (∀ f : OriginalRealCompactTest,
      ((n.sector e).fields.smear (false,s) f.val).act = (n.anchors.fz f).scalar) ∧
    J.calibrated U.fields ∧
    (∀ X : H →L[ℂ] H, GraphComm S.resolution.dense ((n.sector e).fields.fields univ) X →
      ∃ c : ℂ, X = c • 1) ∧ U.gap d ∧ PhysicalSector (n.sector e) d

theorem Realized.threshold (h : Realized U C J ξ) (g : U.gap d) : AtThreshold U C J ξ d := by
  obtain ⟨N,e,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,_⟩ := h
  exact ⟨N,e,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,g,physical (N.sector e) g.1 g.2.1 N.state⟩

theorem Realized.physical (h : Realized U C J ξ) : ∃ d, AtThreshold U C J ξ d := by
  have h₀ := h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,d,g⟩ := h₀
  exact ⟨d,h.threshold g⟩

theorem AtThreshold.realized (h : AtThreshold U C J ξ d) : Realized U C J ξ := by
  obtain ⟨N,e,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,g,_⟩ := h
  exact ⟨N,e,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,d,g⟩

#print axioms XuGap.SelectedSector.AtThreshold
#print axioms XuGap.SelectedSector.Realized.threshold
#print axioms XuGap.SelectedSector.Realized.physical
#print axioms XuGap.SelectedSector.AtThreshold.realized
end XuGap.SelectedSector
