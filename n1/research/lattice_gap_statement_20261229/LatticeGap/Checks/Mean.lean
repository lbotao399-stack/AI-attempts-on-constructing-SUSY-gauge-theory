import LatticeGap.Final

/-! The average of the correlation functions is determined by the lattice. -/

noncomputable section
open Filter MeasureTheory GoT

namespace LatticeGap

theorem mean_corr_unique {tr : Trajectory} {R : Renormalization tr} {v v' : Vacua}
    (h : IsLatticeLimit R v) (h' : IsLatticeLimit R v') {k : ℕ} (V : Fin k → Label)
    (f : Fin k → Test) (hf : TimeOrdered f) :
    ∫ l, v.corr l V f ∂v.μ = ∫ l, v'.corr l V f ∂v'.μ := by
  obtain ⟨B, hB⟩ := h.converges
  obtain ⟨B', hB'⟩ := h'.converges
  obtain ⟨a, -, c⟩ := hB k V f hf
  obtain ⟨a', -, c'⟩ := hB' k V f hf
  -- `first` covers both forms of the clause: for all periods (v1), for large periods (later draft)
  have e : (fun i => B i k V f) =ᶠ[atTop] fun i => B' i k V f := by
    first
    | exact Eventually.of_forall fun i => tendsto_nhds_unique (a i) (a' i)
    | exact (a.and a').mono fun i h => tendsto_nhds_unique h.1 h.2
  exact tendsto_nhds_unique (c.congr' e) c'

end LatticeGap
