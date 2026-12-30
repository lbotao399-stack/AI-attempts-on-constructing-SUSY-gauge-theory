import Recon.Compose.Torus
import Recon.Proof.TorusExpect
import Recon.Proof.TorusField

/-! # The leaf `TorusTranslation` -/

namespace Recon
open LatticeGap LatticeDag.Split LatticeGap.Xi

theorem torusTranslation {P : Programme} (X : Auxiliary P) : TorusTranslation X :=
  Torus.torusTranslation_of Torus.expectMove Torus.fieldMove X

end Recon

#print axioms Recon.torusTranslation
