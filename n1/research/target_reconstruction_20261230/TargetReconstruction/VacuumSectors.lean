import OneVacuum.Leaf
import Recon.Proof.CentralMeasure
import Recon.Proof.LorentzFixed
import Recon.Proof.SectorFibres
import TargetReconstruction.Reconstruction
import TargetReconstruction.VacuumSectors.Average
import TargetReconstruction.VacuumSectors.Compose
import TargetReconstruction.VacuumSectors.FromWightman
import TargetReconstruction.VacuumSectors.Kernel
import TargetReconstruction.VacuumSectors.Levels
import TargetReconstruction.VacuumSectors.SectorCoordinates
import TargetReconstruction.VacuumSectors.Smearing

/-! # Decomposition into sectors with one vacuum (Step 21) -/

namespace TargetReconstruction

/-- **`Sectors`.** A theory with `Wightman` and `Regular` whose vacuum need not be unique is an average of theories with one vacuum. -/
theorem sectors : Sectors :=
  Donor.sectors_of Donor.fromWightman Donor.levels
    (Donor.almostPure_of Recon.lorentzFixed Recon.centralMeasure Recon.sectorFibres OneVacuum.sectorVacuum)
    Donor.tubeKernel Donor.uniformSmearing Donor.smearedAverage Donor.sectorCoordinates Donor.wightman Donor.regularCoordinates

end TargetReconstruction
