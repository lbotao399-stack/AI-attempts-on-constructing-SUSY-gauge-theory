import SectorGap.DipoleSpin
import SectorGap.DipolePrice

/-!
# The regulator criterion and the reconstructed law

The energy qualification appears only in the abstract equivalence.
On the selected lattice it will be supplied by the box argument.
-/

noncomputable section
open scoped Topology
open Filter GoT GoT.Theory LatticeGap LatticeGap.Xi LatticeDag LatticeDag.FieldNodes LatticeDag.NameList
namespace SectorGap.Dipole

variable {P : Programme} {E : Euclid P} {n : Names}

theorem price_spin (l : LatticeFacts P E) (c : ClosedLeaves) (ch : Chosen P E)
    (named : Named P n) (d : Action.NameDims n) (half : Action.HalfMultiplet P)
    (fr : ChargeSquare.RotationComparison P) :
    CurrentSpinHalf P ↔ ∀ s, EnergyZero (P.limit s).T → price s (E.o s) n := by
  rw [spin_iff l c ch named d half fr]
  exact forall_congr' fun s => forall_congr' fun _ => (price_iff (l.points s) n).symm

end SectorGap.Dipole

#print axioms SectorGap.Dipole.price_spin
