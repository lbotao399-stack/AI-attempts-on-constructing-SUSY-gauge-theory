import Recon.Compose.Family
import Recon.Proof.Montel
import Recon.Proof.Quotient
import Recon.Proof.NoZero
import Recon.Proof.LimitMoment
import Recon.Proof.Slopes
import Recon.Proof.EnergyLimit
import Recon.Proof.Recursion
import Recon.Proof.EnergySum
import Recon.Proof.Positive
import Recon.Proof.Vanish

open Recon.Family in
/-- **The leaf.** The limits of the lattice data, the recursion in the volume and its result. -/
theorem Recon.familyAnalysis : LatticeDag.Energy.FamilyAnalysis :=
  familyAnalysis_of montel quotient noZero limitMoment slopes energyLimit recursion energySum positive vanish

#print axioms Recon.familyAnalysis
