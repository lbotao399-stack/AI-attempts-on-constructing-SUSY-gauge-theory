import SelectedSector.MeasuredDisk
import Recon.Proof.Partition

/-! Five remaining estimates in FamilyEstimates, all on the same disk.
No OnePoint, CouplingRate or CouplingShift input. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open ActualU03RadiusBudget948 ActualU03SuperlogDelay948
open ActualU03FixedTrajectory948 ActualU03TrajectoryPacket948 ActualU03Ray948
open ActualU03FitReality948 ActualU03CauchyLine948
open Metric
variable {P : Plateaus} {Cg Cf E x C κ : ℝ} {i N K : ℕ}
    (S : StationaryData P Cg Cf E)
    (A : Delayed x (11 * Real.log P.L₁ / (3 * Real.pi^2)) C K)

variable (hm : 2*κ+(2*Cg+2*Cf+8*E) < x/2)
    (D : ∀ i N, S.corrections x C i N)
open ActualU03UniformFit948 ActualU03TrajectoryResponse948
variable {l : ℕ} (hl : P.L₁ = 3^l)
    (hr : (3:ℝ)/Real.pi^2 * ((K:ℝ)*Real.log P.L₁) +
      (2*Cg+2*Cf+8*E) + 1 < ActualU03RadiusBudget948.radius x/100)
open LatticeGap LatticeDag.Energy LatticeDag.BoundsSplit
variable {p j : ℕ} (hp : P.k p = 1) (hn : P.n₀ = 32*3^j) (hlp : 0 < l)
    (hk : 0 < K)
    (hd : 2*Cg + 2*Cf + 8*E + 2 ≤ (3:ℝ) / Real.pi^2 * ((K:ℝ) * Real.log P.L₁))
    {X U : Type*} {H : RawHistory X U}
    (compute : ∀ i N, H.computes P κ i (S.packet A (D i N)))


variable (W : ℕ → ℕ → ℂ → ℂ)
    (realW : ∀ i N, ∀ t ∈ Icc (0:ℝ) (ActualU03RadiusBudget948.radius x/64), (W i N t).im = 0)

variable (hol : ∀ i N, DifferentiableOn ℂ (W i N) (ball 0 (ActualU03RadiusBudget948.radius x/8)))
    (O : PairedOffsets (S.family A hm D hp hn hl hlp) H K
      (ActualU03RadiusBudget948.radius x/8) W)

include hr hk hd compute hol O in
theorem StationaryData.estimates :
    let B := S.family A hm D hp hn hl hlp
    let V := S.disk A hm D hl hp hn hlp W realW
    let c : ℝ := 3 / Real.pi^2 * (K * Real.log P.L₁) + (2*Cg+2*Cf+8*E) + 1
    PartitionBound V → TwistBound V → SmallBoxes V (l*K) → EnergyGrowth V → EnergyNonneg V →
    0 < c ∧ B.lo + c < B.hi ∧ FamilyEstimates V l K c := by
  intro B V c bound twist small growth sign
  have form : Formulas V W := S.formulas A hm D hl hp hn hlp W realW hol
  have rate : CouplingRate V := S.rate A hm D hl hp hn hlp W realW
  obtain ⟨hc,hlc,shift,two⟩ := S.physical A hm D hl hr hp hn hlp hk hd compute
  have move : periodTransfer V (l*K) K O.price :=
    O.transfer (S := V) form (fun _ _ _ => rfl) two
      (S.forward A hm D hl hr hp hn hlp hk hd compute)
  have point : OnePoint V := period_point (Nat.mul_pos hlp hk) rfl B.lattices.side
    (partitionSize form Recon.partitionHolomorphic rate bound) twist small move
  exact ⟨hc,hlc,bound,point,twist,small,rate,shift,growth,sign⟩

#print axioms XuGap.SelectedSector.StationaryData.estimates
end XuGap.SelectedSector
