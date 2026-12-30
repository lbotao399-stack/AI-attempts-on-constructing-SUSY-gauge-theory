import SelectedSector.CurveFit
import SelectedSector.FitResponse
import LatticeDag.Energy.Family

/-! The derivative bound in Energy.CouplingRate comes from the same
finite fit at each depth. The complex extension is specified explicitly. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open ActualU03FixedTrajectory948 ActualU03TrajectoryPacket948 ActualU03Ray948

open ActualU03UniformFit948 ActualU03HolomorphicFit948 ActualU03FitBounds948
open ActualU03TrajectoryResponse948 Metric Asymptotics
variable {n : ℕ} (P : OriginalFit n)

theorem fit_holomorphic (s : Fin (n+1)) (κ : ℝ) :
    DifferentiableOn ℂ (fitReading P s κ) (targetDisk P) := by
  intro z hz
  have hd := (solved_holomorphic P).differentiableAt (isOpen_ball.mem_nhds hz)
  exact ((differentiableAt_pi.mp hd s).sub_const (2*(κ:ℂ))).differentiableWithinAt

theorem fit_slope (s : Fin (n+1)) (κ : ℝ) {z : ℂ} (hz : z ∈ targetDisk P) :
    ‖deriv (fitReading P s κ) z - 1‖ ≤ 1/399 := by
  have hd := (fit_holomorphic P s κ).differentiableAt (isOpen_ball.mem_nhds hz)
  have h : ‖deriv (fun w : ℂ => fitReading P s κ w - w) z‖ ≤ 1/399 := by
    apply norm_deriv_le_of_lip' (by norm_num)
    filter_upwards [isOpen_ball.mem_nhds (show z ∈ ball (0:ℂ) (P.r 0/8) from hz)] with w hw
    have he (u : ℂ) (hu : u ∈ targetDisk P) : ‖u‖ ≤ P.r 0/8 :=
      (show ‖u‖ < P.r 0/8 by simpa [targetDisk,mem_ball] using hu).le
    rw [show fitReading P s κ w - w - (fitReading P s κ z - z) =
      fitReading P s κ w - fitReading P s κ z - (w-z) by abel]
    exact (fit_response P s κ (he z hz) (he w hw)).trans_eq (by ring)
  rwa [(hd.hasDerivAt.sub (hasDerivAt_id' z)).deriv] at h

open LatticeGap LatticeDag.Energy
variable {fam : CouplingFamily} (S : Disk fam) (pack : ℕ → ∀ N, OriginalFit N) (κ : ℝ)

def fitDisk (h : ∀ i N, ∀ δ ∈ fam.I,
    fitReading (pack i N) (Fin.last N) κ δ = ((fam.tr δ).β i N : ℂ)) : Disk fam :=
  { S with b := fun i N => fitReading (pack i N) (Fin.last N) κ, b_eq := h }

theorem coupling_rate (h : ∀ i N, ∀ δ ∈ fam.I,
    fitReading (pack i N) (Fin.last N) κ δ = ((fam.tr δ).β i N : ℂ))
    (hr : ∀ i N, S.R ≤ (pack i N).r 0 / 8) :
    CouplingRate (fitDisk S pack κ h) := by
  refine ⟨400/399,fun i N => ?_⟩
  have hs : ball (0:ℂ) S.R ⊆ targetDisk (pack i N) := ball_subset_ball (hr i N)
  refine ⟨(fit_holomorphic (pack i N) (Fin.last N) κ).mono hs,fun z hz => ?_⟩
  have hd := fit_slope (pack i N) (Fin.last N) κ (hs hz)
  have ht := norm_add_le (deriv (fitReading (pack i N) (Fin.last N) κ) z - 1) (1:ℂ)
  rw [sub_add_cancel,norm_one] at ht
  exact ht.trans (by linarith only [hd])

#print axioms XuGap.SelectedSector.fit_holomorphic
#print axioms XuGap.SelectedSector.fit_slope
#print axioms XuGap.SelectedSector.fitDisk
#print axioms XuGap.SelectedSector.coupling_rate
end XuGap.SelectedSector
