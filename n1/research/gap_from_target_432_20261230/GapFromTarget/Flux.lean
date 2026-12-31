import GapFromTarget.FluxInputs
import GapFromTarget.Root
import TargetReconstruction.FluxInputs

/-! # The mass gap from the inputs with the flux -/

namespace GapFromTarget

/-- **The clause `charge` of `GapInputs` follows from the flux around one field and one vacuum value.** -/
theorem gapFromFlux : GapFromFlux := by
  intro X T hT hr hc hn S _ P F hd
  filter_upwards [TargetReconstruction.chargeLimits X.toFluxInputs T hT hr hc hn S P F hd] with s ⟨Q, Qstar, h, hl⟩
  exact ⟨Q, Qstar, h, fun α f hf ψ hψ χ hχ => (hl α f hf ψ hψ χ hχ).1⟩

/-- **The root for the mass gap from the flux.** It is conditional: `GapFluxInputs` contains all steps that are not proved. -/
theorem superYangMillsWithGap_of_fluxInputs (X : GapFluxInputs) : SuperYangMillsWithGap := superYangMillsWithGap_of_inputs (X.toGap (gapFromFlux X))

end GapFromTarget
