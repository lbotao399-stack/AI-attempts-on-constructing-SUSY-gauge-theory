import SelectedSector.FiniteDisk
import SelectedSector.GridVacua
import SelectedSector.EnergyWindows
import Recon.Proof.Partition

/-! A common finite list of real moments at the upper endpoint.
K in a disk list and the order for the real grid can differ.
Both lists are prefixes of the same sequences of real integrals. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open LatticeGap LatticeDag.Energy ActualFiniteSU2OverlapU01 Recon.Partition
open ActualU1GaugeAdmissionU01 ActualU1GaugeContinuityU01

variable {fam : CouplingFamily} {S : Disk fam} {W : ℕ → ℕ → ℂ → ℂ} {k : ℕ}

structure MomentTests (d : ∀ i N, DiskList S W i N) (k : ℕ) : Prop where
  disk : nodePrices d
  twist : meshTwist S
  first : meshFloor S k
  growth : growthTests S
  sign : signTests S

theorem moments_iff (form : Formulas S W) (rate : CouplingRate S)
    (volume : ∀ i, 1 ≤ S.L i^4) (d : ∀ i N, DiskList S W i N) :
    MomentTests d k ↔ PartitionBound S ∧ TwistBound S ∧ SmallBoxes S k ∧
      EnergyGrowth S ∧ EnergyNonneg S := by
  constructor
  · intro h
    have b := (disk_iff_nodes form volume d).mpr h.disk
    have size := partitionSize form Recon.partitionHolomorphic rate b
    exact ⟨b,(mesh_twist_iff size).mpr h.twist,(mesh_floor_iff size k).mpr h.first,
      (energy_growth_iff S size rate).mpr h.growth,(energy_sign_iff S size rate).mpr h.sign⟩
  · rintro ⟨b,t,f,g,s⟩
    have size := partitionSize form Recon.partitionHolomorphic rate b
    exact ⟨(disk_iff_nodes form volume d).mp b,(mesh_twist_iff size).mp t,
      (mesh_floor_iff size k).mp f,(energy_growth_iff S size rate).mp g,
      (energy_sign_iff S size rate).mp s⟩

theorem moments_of_prefix_and_probe (form : Formulas S W) (rate : CouplingRate S)
    (volume : ∀ i, 1 ≤ S.L i^4) {d : ∀ i N, DiskList S W i N} (b : nodePrices d)
    (prefixes : endpointPrices fam)
    (probe : ∀ i < k, ∀ x ∈ fam.I, ∃ a > 0, ∀ᶠ N in atTop, magneticProbe S i N x a)
    (growth : growthTests S) (sign : signTests S) : MomentTests d k := by
  have cap := (disk_iff_nodes form volume d).mpr b
  have size := partitionSize form Recon.partitionHolomorphic rate cap
  exact ⟨b,(mesh_twist_iff size).mp (twist_of_endpoint S cap prefixes),
    (mesh_floor_iff size k).mp (small_boxes_probe S size probe),growth,sign⟩

#print axioms XuGap.SelectedSector.MomentTests
#print axioms XuGap.SelectedSector.moments_iff
#print axioms XuGap.SelectedSector.moments_of_prefix_and_probe
end XuGap.SelectedSector
