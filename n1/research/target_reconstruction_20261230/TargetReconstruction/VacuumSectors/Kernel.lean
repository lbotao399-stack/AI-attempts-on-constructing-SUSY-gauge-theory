import TargetReconstruction.VacuumSectors.Nodes
import TargetReconstruction.Reconstruction.FullBoundary

/-! # Kernels for the functions in the tube (node `TubeKernel`) -/

namespace TargetReconstruction.Donor
open GoT LatticeGap LatticeDag.Sectors

/-- **`TubeKernel`.** One family of Schwartz functions gives the function in the tube of each theory. -/
theorem tubeKernel : TubeKernel := fun k => by
  obtain ⟨R, cR, h⟩ := Recon.exists_kernels k
  exact ⟨R, cR, fun T hF hs v Φ hΦ => ⟨(h T (.of_fields hF hs) v Φ hΦ).1, fun g _ => ((h T (.of_fields hF hs) v Φ hΦ).2 g).2⟩⟩

end TargetReconstruction.Donor
