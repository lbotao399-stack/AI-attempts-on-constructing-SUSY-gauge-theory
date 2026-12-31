import TargetProductPeriods.AtomModes

/-! Supply the same window and actual row limits to both integrals in Fourier inversion. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}

def HasTestModes (G : Points V) (j : (Paper.Field → ℂ) →ₗ[ℂ] V)
    (c : SU2 → ℝ) (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ)
    (Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ) : Prop :=
  ∀ k (l : Fin k → Paper.Field) (K : Set (Sites k)), IsCompact K → K ⊆ ordered k →
    ∃ b : TestSpace (Sites k), TestModes G j c N a β Z l b ∧ ∀ y ∈ K, b y = 1

theorem HasTestModes.windows (h : HasTestModes G j c N a β Z) :
    WindowReads G j c N a β Z := by
  intro k l K hK hO
  obtain ⟨b,⟨hb,M⟩,he⟩ := h k l K hK hO
  obtain ⟨C,q,_,hq⟩ := M.bound
  obtain ⟨p,hp⟩ := M.rows
  refine ⟨b,fun m ξ => capLimit (fun n => response c N a β Z l m n b ξ),p,q,C,hb,he,
    Eventually.of_forall M.convergence,?_,?_⟩
  · filter_upwards [hq] with m hm
    exact Eventually.of_forall fun ξ => (hm ξ).cap.2
  filter_upwards [hq,hp] with m hm hn
  exact ⟨Eventually.of_forall fun ξ => (hm ξ).cap.1,hn⟩

end
end TargetReconstruction.UniformOrder
