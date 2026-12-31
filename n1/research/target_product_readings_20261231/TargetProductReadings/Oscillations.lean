import TargetProductReadings.Responses

/-! A controlled joint window for every ordered compact suffices, with a constant outer symbol. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {R : ℕ → Regulator} {k : ℕ} {l : Fin k → Paper.Field}

def HasWindows (G : Points V) (j : (Paper.Field → ℂ) →ₗ[ℂ] V)
    (c : SU2 → ℝ) (R : ℕ → Regulator) : Prop :=
  ∀ k (l : Fin k → Paper.Field) (K : Set (Sites k)), IsCompact K → K ⊆ ordered k →
    ∃ b, Controlled G j c R l b ∧ ∀ y ∈ K, b y = 1

theorem HasWindows.reads (h : HasWindows G j c R) :
    WindowReads G j c (rows R Regulator.size) (rows R Regulator.mesh)
      (rows R Regulator.beta) (rows R Regulator.Z) := by
  intro k l K hK hO
  obtain ⟨b,hb,he⟩ := h k l K hK hO
  obtain ⟨C,p,hC,H⟩ := hb.bound
  refine ⟨b,fun _ => answer G j l b,p,p,C,hb.time,he,
    Eventually.of_forall fun _ => tendsto_const_nhds,?_,?_⟩
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun ξ =>
      le_of_tendsto (hb.convergence ξ).norm (Eventually.of_forall fun n => H n ξ)
  · exact Eventually.of_forall fun _ =>
      ⟨Eventually.of_forall hb.convergence,C,hC,Eventually.of_forall H⟩

end
end TargetReconstruction.UniformOrder
