import Recon.Compose.Moment
import Recon.Proof.MomentZeros
import Recon.Proof.MomentHarnack
import Recon.Proof.MomentIntegral

open Recon.Moment in
/-- **The leaf.** A bounded holomorphic function that is not small at one point is rarely small on the real axis. -/
theorem Recon.analyticMoment : LatticeDag.Energy.AnalyticMoment := analyticMoment_of factorization harnack zeroMoment

#print axioms Recon.analyticMoment
