import GapAverage.Nodes
import TargetReconstruction.AverageInputs.Charges
import TargetReconstruction.FluxInputs.Charge

open MeasureTheory Filter TargetReconstruction
open scoped Topology InnerProductSpace

namespace GapAverage

/-- In almost every sector the current converges to the charge between words in all labels. -/
theorem chargeNode : ChargeNode := by
  intro X T hT rT hc hn S _ P F dec
  obtain ⟨w, all⟩ := Average.wardAll X
  filter_upwards [sectorWard X.V X.o T hT rT X.countable S P F dec X.δ
    (fun α => Ward.realWardNode X.V X.o X.G T hT hc (X.δ α) (w.ward α))
    (Ward.realRotationNode X.V X.o X.G T hT hn X.δ w),
    Average.currents X T hT rT hc S P F dec, all T hT rT hc S P F dec] with s ⟨Q, Qstar, laws, words⟩ currents limits
  refine ⟨Q, Qstar, Ward.charges_of laws words currents, fun α h hh ψ hψ χ hχ => ?_⟩
  refine Flux.limit_words (ψ : (F s).H) (fun R => (F s).field _ (h R)) (Q α) (fun u Ω hΩ => ?_) χ hχ
  rw [(words α u Ω hΩ).1]
  exact (limits α).charge h hh Ω hΩ ψ hψ u

end GapAverage
