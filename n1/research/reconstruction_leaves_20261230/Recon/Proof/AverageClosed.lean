import Recon.Compose.Closed
import Recon.Proof.AverageSmall

/-- **The leaf.** The average of the field equation is exact. -/
theorem Recon.averageClosed : LatticeDag.Ring.AverageClosed :=
  Recon.averageClosed_of Recon.Closed.variationSmall Recon.Closed.averageSmall

#print axioms Recon.averageClosed
