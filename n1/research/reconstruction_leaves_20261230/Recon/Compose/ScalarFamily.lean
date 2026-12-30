import LatticeDag.Split.Partition
import Recon.Proof.OnePoint
import Recon.Proof.Partition

/-!
# The estimates of the family with `ScalarShift` in place of `OnePoint`

The number of leaves is the same: a lower bound of the partition function of A in all volumes is exchanged for a comparison of two scalars on one lattice.
The price is a condition on the interval of the couplings: it is at least `4 C₁` long, while the root theorems ask for more than `C₁`.
-/

noncomputable section
open Set LatticeGap LatticeDag

namespace Recon

/-- `LatticeDag.Energy.FamilyEstimates` with `ScalarShift` in place of `OnePoint`. The other seven leaves are the same propositions. -/
structure ScalarEstimates {fam : CouplingFamily} (S : Energy.Disk fam) (l K : ℕ) (C₁ : ℝ) : Prop where
  bound : Energy.PartitionBound S
  scalar : ScalarShift S l K C₁
  twist : Energy.TwistBound S
  small : Energy.SmallBoxes S (l * K)
  coupling : Energy.CouplingRate S
  shift : Energy.CouplingShift fam l K C₁
  growth : Energy.EnergyGrowth S
  sign : Energy.EnergyNonneg S

/-- The longer interval contains the one that the root theorems of the DAG package ask for. -/
theorem room {fam : CouplingFamily} {C₁ : ℝ} (h0 : 0 < C₁) (hI : fam.lo + 4 * C₁ ≤ fam.hi) : fam.lo + C₁ < fam.hi := by linarith

/-- **`OnePoint` is not needed as a leaf.** -/
theorem ScalarEstimates.strong {fam : CouplingFamily} {S : Energy.Disk fam} {j l K : ℕ} {C₁ : ℝ} (e : ScalarEstimates S l K C₁) (h : Energy.Lattices fam j l) (hK : 0 < K)
    (h0 : 0 < C₁) (hI : fam.lo + 4 * C₁ ≤ fam.hi) {W : ℕ → ℕ → ℂ → ℂ} (form : Energy.Formulas S W) : Energy.FamilyEstimates S l K C₁ :=
  ⟨e.bound, OnePt.onePoint h hK h0 hI (Energy.partitionSize form partitionHolomorphic e.coupling e.bound) e.twist e.small e.shift e.scalar,
    e.twist, e.small, e.coupling, e.shift, e.growth, e.sign⟩

end Recon

#print axioms Recon.ScalarEstimates.strong
