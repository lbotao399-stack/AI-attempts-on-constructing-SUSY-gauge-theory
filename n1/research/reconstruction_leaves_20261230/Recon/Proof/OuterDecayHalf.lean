import Recon.Compose.Vacuum
import Recon.Proof.VacLatticeSum
import Recon.Proof.VacPartition
import Recon.Proof.VacProfileShift
import Recon.Proof.VacChargeNorm
import Recon.Proof.VacWordNorm
import Recon.Proof.VacChargeVacuum
import Recon.Proof.VacOddWord
import Recon.Proof.VacWardConserves
import Recon.Proof.VacFluxOfPair

/-! # The leaf `OuterDecayHalf`, assembled -/

noncomputable section
open GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag LatticeDag.FieldNodes LatticeDag.Split LatticeDag.Xi LatticeDag.NameList

namespace Recon

/-- If the vacuum energy is zero, the localized charge has no vacuum value beside an odd word, unless this depends on the edge of the charge. -/
theorem chargeVacuum : Vac.ChargeVacuum := Vac.chargeVacuum (Vac.chargeNorm Vac.latticeSum Vac.partition) Vac.wordNorm Vac.profileShift

/-- **The leaf `OuterDecayHalf`.** At zero vacuum energy the flux of `J_α` around one field tends to zero. The hypotheses are what `LatticeDag.Split.part_of_facts` has before it uses this leaf. -/
theorem outerDecayHalf {P : Programme} {E : Euclid P} {R' : Renormalization P.tr} {n : Names} (words : Ordered.SeparatedWordsO P R' E) (facts : LatticeFacts P E)
    (built : ∀ s, Built s.S (E.G s) (E.o s) (P.limit s)) (star : ∀ s, (E.o s).star = ρ) (pa : ParityIsLattice E) (named : Named P n) (mirror : Construct.MirrorList n)
    (odd : Energy.OddNames n) (ward : Ordered.WardBesideHalf P R' n) : Ordered.OuterDecayHalf P R' n :=
  Vac.outerDecayHalf chargeVacuum Vac.oddWord (Vac.fluxOfPair Vac.oddWord) Vac.wardConserves words facts built star pa named mirror odd ward

end Recon
