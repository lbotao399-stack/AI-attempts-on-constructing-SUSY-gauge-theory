import SelectedSector.PairedShift
import SelectedSector.FittedOverlap

/-! Choose the width and the displacement on the original, unselected
family. The shift has a nonempty open interval. -/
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

include hr hk hd compute in
theorem StationaryData.physical :
    let B := S.family A hm D hp hn hl hlp
    let c : ℝ := ((3:ℝ) / Real.pi^2 * ((K:ℝ) * Real.log P.L₁) + (2*Cg + 2*Cf + 8*E) + 1)
    0 < c ∧ B.lo + c < B.hi ∧ CouplingShift B.interval.family l K c ∧
      TwoBoxes B.interval.family (l*K) K c := by
  intro B c
  have he : CouplingShift B.interval.family l K c := by
    apply B.pairedShift (H := H) hk hd
    · exact fun i N j _ => S.delay A D i N j
    · exact fun i N _ hz => S.inside A D hl hr i N hz
    · exact compute
  refine ⟨?_,?_,he,B.lattices.twoBoxes hk he⟩
  · unfold c
    linarith only [hd,S.price]
  · change 0 + c < ActualU03RadiusBudget948.radius x/64
    unfold c
    linarith only [hr,A.radius_pos]

#print axioms XuGap.SelectedSector.StationaryData.physical
end XuGap.SelectedSector
