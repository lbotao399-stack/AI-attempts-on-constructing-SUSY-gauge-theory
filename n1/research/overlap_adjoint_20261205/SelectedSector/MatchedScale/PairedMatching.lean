import SelectedSector.PairedSuffix
import SelectedSector.MatchedBare

/-! The bare match needs one input state and the physical transition
readings where the finer equations hold. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open ActualU03FixedTrajectory948 ActualU03TrajectoryPacket948 ActualU03FitReality948
open ActualU03UniformFit948 ActualU03TrajectoryResponse948

variable {X U : Type*} {M : Plateaus} {i n K l : ℕ} {κ : ℝ}
variable {H : RawHistory X U} {P : OriginalFit n} {Q : OriginalFit (n+K)}

theorem RawHistory.matched (hl : M.L₁ = 3^l)
    (hP : H.computes M κ (i+l*K) P) (hQ : H.computes M κ i Q)
    (base : P.x = Q.x) (hc : conjugate Q.c = Q.c)
    (hd : ∀ b j, Q.delta (conjugate b) j = star (Q.delta b j))
    {δ t : ℝ} (hδ : |δ| ≤ P.r 0/8) (ht : |t| ≤ Q.r 0/8)
    (ha : restrictFit n K (solved Q t) ∈ box P.c P.R)
    (he : displacementAt Q (sharedLevel K (0 : Fin (n+1))) t = δ) :
    fitReading P (Fin.last n) κ δ = fitReading Q (Fin.last (n+K)) κ t := by
  have hz : ‖(t:ℂ)‖ ≤ Q.r 0/8 := by simpa using ht
  have hr := solved_real Q hc hd ht
  have h₀ := displacement_complex Q _ hr hc he
  rw [← base] at h₀
  have hp := RawHistory.descend hl hP hQ (solved_spec Q t hz).1 hr ha
    (consecutive_solved Q hz)
  have e := consecutive_unique P _ (z := δ) (by simpa using hδ) ha h₀ hp
  rw [fitReading,fitReading,← e,restrictFit,shared_last]

#print axioms XuGap.SelectedSector.RawHistory.matched
end XuGap.SelectedSector
