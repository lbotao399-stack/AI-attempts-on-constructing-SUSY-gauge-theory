import TargetReconstruction.Root.Nodes
import TargetReconstruction.OneSequence

namespace TargetReconstruction
open MeasureTheory Paper

/-- A single diagonal choice preserves the lattice limits, positive spacings and parity blocks. -/
theorem limitNode : LimitNode := by
  intro V _ _ G j c N a β Z h
  obtain ⟨S, hcutoff, hvolume⟩ := h.converges
  obtain ⟨n, _, ha, hβ, hperiod, hcorr⟩ := oneSequence c N a β Z S
    (fun k l f => ∫ y : Fin k → Space, f y * (∏ i, timeFactor (l i)) * G k y fun i => j (unit (l i)))
    h.spacing h.coupling h.period hcutoff hvolume h.bounded
  exact ⟨fun m => N m (n m), fun m => a m (n m), fun m => β m (n m), fun m => Z m (n m),
    fun m => h.positive m (n m), ha, hperiod, hβ, fun m => h.blocks m (n m), hcorr⟩

end TargetReconstruction
