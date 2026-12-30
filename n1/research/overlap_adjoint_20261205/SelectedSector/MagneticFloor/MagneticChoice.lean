import SelectedSector.MeasuredChoice
import SelectedSector.SiteDisk
import SelectedSector.TwistInterval
import SelectedSector.FluxBoxes

/-! Same history, same two real matching directions, same
subtraction. Choose the dense list before imposing any one of
the three finite estimates. The two estimates on the limiting
energy remain explicit. -/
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
theorem StationaryData.magnetic :
    let B := S.family A hm D hp hn hl hlp
    let V := S.disk A hm D hl hp hn hlp W realW
    let c : ℝ := 3 / Real.pi^2 * (K * Real.log P.L₁) + (2*Cg+2*Cf+8*E) + 1
    ∃ R : Set ℝ, R ⊆ B.interval.family.I ∧ R.Countable ∧ B.interval.family.I ⊆ closure R ∧
    (B.siteReadings V → (∀ i, ∀ δ ∈ R, B.twistAt V i δ) →
    (∀ i < l*K, ∀ δ ∈ B.interval.family.I, blockedPatch V δ i) →
    EnergyGrowth V → EnergyNonneg V →
    ∃ (h₀ : 0 < c) (h₁ : B.lo + c < B.hi),
      let F := cut B.interval.family h₀ h₁
      ∃ T : Boxes F, T.w = V.w ∧ FamilyLeaves T ∧
        ∀ L : ℕ → ℝ → Prop, (∀ n, ∀ᵐ δ ∂volume.restrict F.I, L n δ) →
          ∃ δ ∈ F.I, (∀ n, L n δ) ∧ ∃ (r : ℕ → ℕ) (hr : StrictMono r),
            let tr := (F.tr δ).sub r T.c hr T.mono
            Choice tr ∧ LatticeDag.ExplicitLattice tr j l ∧
            VacuumLower (tr := tr) (fun i N => (W (r i) (T.c N) δ).re)) := by
  intro B V c
  obtain ⟨R,sub,cnt,dense,good⟩ := countable_twist B
  refine ⟨R,sub,cnt,dense,?_⟩
  intro localRead turns flat growth sign
  have bound : PartitionBound V := EveryDepth.size_of_sites localRead
  have form : Formulas V W := S.formulas A hm D hl hp hn hlp W realW hol
  have rate : CouplingRate V := S.rate A hm D hl hp hn hlp W realW
  have size := partitionSize form Recon.partitionHolomorphic rate bound
  have twist := (good V size turns).1
  have small := blocked_boxes size flat
  exact S.choose A hm D hl hr hp hn hlp hk hd compute W realW hol O bound twist small growth sign

#print axioms XuGap.SelectedSector.StationaryData.magnetic
end XuGap.SelectedSector
