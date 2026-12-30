import Recon.Proof.AlgLaws
import Recon.Proof.FarCommute
import Recon.Proof.Lift
import Recon.Proof.MeanErgodic
import Recon.Proof.SpectralMeasure

/-! # The leaf `CentralMeasure` -/

namespace Recon

/-- The labels of the vacua are one probability space, with projections that commute with the fields. -/
theorem centralMeasure : LatticeDag.Sectors.CentralMeasure :=
  Cen.centralMeasure_of_nodes Cen.meanErgodic Cen.algLaws Cen.farCommute spectralMeasure Cen.liftExists Cen.liftLaws

end Recon
