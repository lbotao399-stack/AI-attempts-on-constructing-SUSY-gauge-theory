import SelectedSector.SitePrices
import SelectedSector.MeasuredDisk

/-! The disk has physical side 3^i. Give each coefficient
its original site at level zero, for both readings at the same
argument. The cost constant must be common to all periods. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open LatticeGap LatticeDag.Energy
variable {B : EveryDepth} {S : Disk B.interval.family}

def EveryDepth.siteReadings (B : EveryDepth) (S : Disk B.interval.family) : Prop :=
  ∃ C : ℝ, ∀ i N, ∀ z ∈ Metric.ball (0 : ℂ) S.R,
    fromSites C (B.P.sites i 0) (S.F i N z) ∧ fromSites C (B.P.sites i 0) (S.FP i N z)

theorem EveryDepth.size_of_sites (b : B.siteReadings S) : PartitionBound S := by
  obtain ⟨C,h⟩ := b
  refine ⟨C*(B.P.n₀:ℝ)^4,fun i N z hz => ?_⟩
  have hv : C*((B.P.sites i 0:ℕ):ℝ)^4 = C*(B.P.n₀:ℝ)^4 * S.L i^4 := by
    rw [Disk.L,B.lattices.side]
    simp only [Plateaus.sites,pow_zero,mul_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring
  rw [←hv]
  exact ⟨(h i N z hz).1.bound,(h i N z hz).2.bound⟩

#print axioms XuGap.SelectedSector.EveryDepth.siteReadings
#print axioms XuGap.SelectedSector.EveryDepth.size_of_sites
end XuGap.SelectedSector
