import TheoryCanonical

/-!
# The single-vector measurement recovers the original variational threshold

The theory need not be given together with a chart. Any chart returned
by the model construction has the same energy endpoint.
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace GoT.Physical
open GoT.Ward

variable {T : Theory}

theorem readout (h : SYM T) :
    Nonempty (Model T) ∧ ∀ M : Model T,
      threshold T = -Real.log ‖M.J.buffer - M.J.cut 0‖ ∧
      Dense M.J.bottomProbes ∧
      ∀ v ∈ M.J.bottomProbes,
        (∀ d : ℝ, 0 < d → (T.U.SpectrumIn (gapped d) ↔ M.J.denseRead {v} d)) ∧
        (∀ n, 0 < M.J.evenReading v n) ∧
        (∀ n, threshold T < M.J.effectiveMass v n) ∧
        Antitone (M.J.effectiveMass v) ∧
        Tendsto (M.J.effectiveMass v) atTop (𝓝 (threshold T)) := by
  refine ⟨model_exists h, fun M => ?_⟩
  obtain ⟨_, _, _, dense, all⟩ := probe h M
  refine ⟨threshold_eq h M, dense, fun v hv => ?_⟩
  rw [threshold_eq h M]
  exact ⟨fun _ hd => spectrum_iff_probe h M hv hd, (all v hv).2⟩

#print axioms GoT.Physical.readout
end GoT.Physical
