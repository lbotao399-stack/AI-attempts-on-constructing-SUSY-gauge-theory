import SelectedSector.PhysicalShift
import SelectedSector.FitPartition
import SelectedSector.SamePartition

/-! Start from the signed stationary readings, the actual
corrections and one holomorphic vacuum scalar. -/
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

def StationaryData.disk : Disk (S.family A hm D hp hn hl hlp).interval.family :=
  (S.family A hm D hp hn hl hlp).interval.disk
    (R := ActualU03RadiusBudget948.radius x/8)
    (div_pos A.radius_pos (by norm_num)) le_rfl
    (show ActualU03RadiusBudget948.radius x/64 ≤ ActualU03RadiusBudget948.radius x/8/8
      by linarith) W realW

theorem StationaryData.rate :
    CouplingRate (S.disk A hm D hl hp hn hlp W realW) := by
  unfold disk
  exact FitInterval.couplingRate _ _ _ _ _ _ (S.disk_room A D)

theorem StationaryData.formulas
    (hol : ∀ i N, DifferentiableOn ℂ (W i N) (ball 0 (ActualU03RadiusBudget948.radius x/8))) :
    Formulas (S.disk A hm D hl hp hn hlp W realW) W := by
  unfold disk
  exact FitInterval.formulas _ _ _ _ _ _ hol

include hr hk hd compute hm hp hn hlp hl in
theorem StationaryData.forward (i N : ℕ) (y : ℝ) (hy : |y| ≤ ActualU03RadiusBudget948.radius x/8/8) :
    ∃ t : ℝ, |t| ≤ ActualU03RadiusBudget948.radius x/8/4 ∧
      fitReading (S.packet A (D (i+l*K) N)) (Fin.last N) κ t =
        fitReading (S.packet A (D i (N+K))) (Fin.last (N+K)) κ y := by
  let B := S.family A hm D hp hn hl hlp
  apply B.forward (H := H) (div_pos A.radius_pos (by norm_num : (0:ℝ) < 8))
    (S.disk_room A D) hk hd _ (fun i N j _ => S.delay A D i N j)
    (fun i N _ h => S.inside A D hl hr i N h) compute i N y hy
  change 3 / Real.pi^2 * (K * Real.log P.L₁) + (2*Cg + 2*Cf + 8*E) + 1 ≤
    ActualU03RadiusBudget948.radius x/8/8
  linarith only [hr,A.radius_pos]

#print axioms XuGap.SelectedSector.StationaryData.disk
#print axioms XuGap.SelectedSector.StationaryData.rate
#print axioms XuGap.SelectedSector.StationaryData.formulas
#print axioms XuGap.SelectedSector.StationaryData.forward
end XuGap.SelectedSector
