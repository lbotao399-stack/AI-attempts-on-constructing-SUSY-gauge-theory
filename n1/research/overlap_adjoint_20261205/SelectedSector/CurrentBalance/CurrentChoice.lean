import SelectedSector.MomentChoice
import SelectedSector.CurrentBalance

/-! The disk and the two real vacuum grids use the original moments. The two energy tests now follow from signed insertions. All measurements are on the fitted trajectory. -/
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
theorem StationaryData.current_choice
    (finiteW : ∀ i N, ∃ B : ℝ, ∀ z ∈ ball (0:ℂ) (ActualU03RadiusBudget948.radius x/8),
      -B ≤ (W i N z).re) :
    let B := S.family A hm D hp hn hl hlp
    let V := S.disk A hm D hl hp hn hlp W realW
    let c : ℝ := 3 / Real.pi^2 * (K * Real.log P.L₁) + (2*Cg+2*Cf+8*E) + 1
    ∃ d : ∀ i N, DiskList V W i N, nodePrices d → meshTwist V → meshFloor V (l*K) →
    ∀ J : ∀ δ, Notes (B.interval.family.tr δ), currentMeasurements V J l →
    ∃ (h₀ : 0 < c) (h₁ : B.lo + c < B.hi),
      let F := cut B.interval.family h₀ h₁
      ∃ T : Boxes F, T.w = V.w ∧ FamilyLeaves T ∧
        ∀ L : ℕ → ℝ → Prop, (∀ n, ∀ᵐ δ ∂volume.restrict F.I, L n δ) →
          ∃ δ ∈ F.I, (∀ n, L n δ) ∧ ∃ (r : ℕ → ℕ) (hr : StrictMono r),
            let tr := (F.tr δ).sub r T.c hr T.mono
            Choice tr ∧ LatticeDag.ExplicitLattice tr j l ∧
            VacuumLower (tr := tr) (fun i N => (W (r i) (T.c N) δ).re) := by
  intro B V c
  have f : Formulas V W := S.formulas A hm D hl hp hn hlp W realW hol
  have rate : CouplingRate V := S.rate A hm D hl hp hn hlp W realW
  obtain ⟨d,select⟩ := S.moment_choice A hm D hl hr hp hn hlp hk hd compute W realW hol O finiteW
  have volumes : ∀ i, 1 ≤ V.L i^4 := by
    intro i
    rw [Disk.L,B.lattices.side]
    exact one_le_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3))
  refine ⟨d,fun nodes twist first J readings => select ?_⟩
  have b := (disk_iff_nodes f volumes d).mpr nodes
  have size := partitionSize f Recon.partitionHolomorphic rate b
  obtain ⟨growth,sign⟩ := energy_of_measurements B.lattices size readings
  exact ⟨nodes,twist,first,(energy_growth_iff V size rate).mp growth,
    (energy_sign_iff V size rate).mp sign⟩

#print axioms XuGap.SelectedSector.StationaryData.current_choice
end XuGap.SelectedSector
