import SelectedSector.MeasuredChoice
import SelectedSector.MomentTests

/-! The disk lists can be selected before all five uniform
estimates and the countable family of almost-everywhere tests.
Only a finite-lattice lower bound on the real part of W is
needed in order to select them. -/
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
theorem StationaryData.moment_choice
    (finiteW : ∀ i N, ∃ B : ℝ, ∀ z ∈ ball (0:ℂ) (ActualU03RadiusBudget948.radius x/8),
      -B ≤ (W i N z).re) :
    let B := S.family A hm D hp hn hl hlp
    let V := S.disk A hm D hl hp hn hlp W realW
    let c : ℝ := 3 / Real.pi^2 * (K * Real.log P.L₁) + (2*Cg+2*Cf+8*E) + 1
    ∃ d : ∀ i N, DiskList V W i N, MomentTests d (l*K) →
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
  obtain ⟨d⟩ := diskLists V W rate (finiteFactor_of_real_bound rate finiteW)
  have volumes : ∀ i, 1 ≤ V.L i^4 := by
    intro i
    rw [Disk.L,B.lattices.side]
    exact one_le_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3))
  refine ⟨d,fun tests => ?_⟩
  obtain ⟨b,t,p',g,s⟩ := (moments_iff f rate volumes d).mp tests
  exact S.choose A hm D hl hr hp hn hlp hk hd compute W realW hol O b t p' g s

#print axioms XuGap.SelectedSector.StationaryData.moment_choice
end XuGap.SelectedSector
