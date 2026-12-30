import SectorRunning.Read

/-! A single subsequence for all polarized readings and both dilations. -/
noncomputable section
namespace SectorRunning
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory GoT GoT.Theory LatticeGap
open scoped InnerProductSpace ComplexConjugate
variable {T : Theory} {D : Decomposition T}
open SectorFourth

theorem Readout.measure {b : ℕ → D.Λ → ℂ} {u : ℕ → ℂ} {v : ℕ → ℝ} {z : ℂ}
    (hd : Decomposes D) (h : ∀ n, Readout D (b n) (u n) (v n))
    (hu : Tendsto u atTop (𝓝 z)) (hv : Tendsto v atTop (𝓝 (‖z‖^2))) :
    TendstoInMeasure D.μ b atTop (fun _ => z) := by
  haveI := D.prob
  apply measure_of_loss (fun n => ((h n).bound hd z).1)
  have hz := budget_limit hu hv z
  rw [budget_zero] at hz
  exact squeeze_zero (fun _ => integral_nonneg fun _ => loss_pos _ _)
    (fun n => ((h n).bound hd z).2) hz

theorem common_readout {J : Type} [Fintype J] {b : ℕ → J → D.Λ → ℂ}
    {u : ℕ → J → ℂ} {v : ℕ → J → ℝ} {z : J → ℂ}
    (hd : Decomposes D) (h : ∀ n j, Readout D (b n j) (u n j) (v n j))
    (hu : ∀ j, Tendsto (fun n => u n j) atTop (𝓝 (z j)))
    (hv : ∀ j, Tendsto (fun n => v n j) atTop (𝓝 (‖z j‖^2))) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∀ᵐ a ∂D.μ,
      ∀ i, Tendsto (fun n => b (p n) i a) atTop (𝓝 (z i)) := by
  have hm (j : J) : TendstoInMeasure D.μ (fun n => b n j) atTop (fun _ => z j) :=
    Readout.measure hd (fun n => h n j) (hu j) (hv j)
  obtain ⟨p,hp,ha⟩ := along hm Finset.univ
  exact ⟨p,hp,ha.mono fun _ ha i => ha i (Finset.mem_univ i)⟩

#print axioms SectorRunning.Readout.measure
#print axioms SectorRunning.common_readout

end SectorRunning
end
