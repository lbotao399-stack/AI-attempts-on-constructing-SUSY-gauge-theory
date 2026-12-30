import Recon.Stmt.Free
import Recon.Proof.OpeTools

/-!
# The node `Shape`: the coefficients of the free product are smooth away from `0`
-/

noncomputable section

open Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free

/-- **The node `Shape`.** -/
theorem shape : Shape := fun ℓ n A V => ((sm_ope n A V).map ℓ).smooth

example : Shape := shape

end Recon.Free

#print axioms Recon.Free.shape
