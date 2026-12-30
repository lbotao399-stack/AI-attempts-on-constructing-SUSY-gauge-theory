import SelectedSector.ShiftInverse

/-! The two bare coordinates are equal after matching the value at
level K. Preserve the correction prefix and the common subtraction. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open ActualU03FixedTrajectory948 ActualU03TrajectoryPacket948 ActualU03Ray948

open ActualU03UniformFit948 ActualU03HolomorphicFit948 ActualU03FitBounds948
open ActualU03TrajectoryResponse948 Metric Asymptotics
open ActualU03FitReality948
variable {n K : ℕ} {P : OriginalFit n} {Q : OriginalFit (n+K)}

theorem AlignedLevels.matching (h : AlignedLevels P Q) (κ : ℝ)
    (hc : conjugate Q.c = Q.c)
    (hd : ∀ b j, Q.delta (conjugate b) j = star (Q.delta b j))
    {δ t : ℝ} (hδ : |δ| ≤ P.r 0/8) (ht : |t| ≤ Q.r 0/8)
    (he : displacementAt Q (sharedLevel K (0 : Fin (n+1))) t = δ) :
    fitReading P (Fin.last n) κ δ = fitReading Q (Fin.last (n+K)) κ t := by
  have hr := solved_real Q hc hd ht
  have h₀ := displacement_complex Q _ hr hc he
  rw [← h.base] at h₀
  have e := h.restrict (y := δ) (z := t) (by simpa using hδ) (by simpa using ht) hr h₀
  have el : sharedLevel K (Fin.last n) = Fin.last (n+K) :=
    Fin.ext (show K+n=n+K from Nat.add_comm _ _)
  rw [fitReading,fitReading,← e,restrictFit,el]

theorem AlignedLevels.shift (h : AlignedLevels P Q) (κ : ℝ)
    (hc : conjugate Q.c = Q.c)
    (hd : ∀ b j, Q.delta (conjugate b) j = star (Q.delta b j))
    {δ C d B : ℝ} (hC : 0 ≤ C)
    (hδ : |δ| ≤ P.r 0/8) (room : ∀ t ∈ Icc (δ-C) δ, |t| ≤ Q.r 0/8)
    (hr : |(∑ j ∈ Finset.range K, (Q.m j).re) + d| ≤ B)
    (hl : 1 ≤ d - B - ∑ j ∈ Finset.range K, Q.d j)
    (hu : d + B + (∑ j ∈ Finset.range K, Q.d j) ≤ C) :
    ∃ t ∈ Icc (δ-C) δ, 1 ≤ δ-t ∧
      fitReading P (Fin.last n) κ δ = fitReading Q (Fin.last (n+K)) κ t := by
  let s := sharedLevel K (0 : Fin (n+1))
  have drift (t : ℝ) (ht : t ∈ Icc (δ-C) δ) :
      t + 1 ≤ displacementAt Q s t ∧ displacementAt Q s t ≤ t+C :=
    drift_interval Q s hr hl hu (room t ht)
  obtain ⟨t,⟨ht,et⟩,_⟩ := displacement_inverse Q s hC room drift
  exact ⟨t,ht,by linarith only [(drift t ht).1,et],h.matching κ hc hd hδ (room t ht) et⟩

#print axioms XuGap.SelectedSector.AlignedLevels.matching
#print axioms XuGap.SelectedSector.AlignedLevels.shift
end XuGap.SelectedSector
