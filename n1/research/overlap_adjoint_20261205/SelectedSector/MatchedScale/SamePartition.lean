import SelectedSector.ScaleOffset
import SelectedSector.PhysicalVolume
import SelectedSector.PeriodPoint

/-! Division periods (2). The zA integral is the same one,
including the unscaled site number and zero gluino mass. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open LatticeGap LatticeDag.Energy LatticeDag.BoundsSplit

open ActualFiniteSU2OverlapU01 ActualU03TrajectoryPacket948
open ActualU03FixedTrajectory948 ActualU03FitReality948 ActualU03UniformFit948

open ActualU03GaugeReading948
variable {X U : Type*} {H : RawHistory X U}
    {B : EveryDepth} {K : ℕ} {W : ℕ → ℕ → ℂ → ℂ} {R : ℝ}


theorem zA_identical {m n : ℕ} [NeZero m] [NeZero n] {a b : ℂ}
    (e : m = n) (h : a = b) : zA m a = zA n b := by
  subst m a
  rfl

variable {S : Disk B.interval.family} (O : PairedOffsets B H K S.R W)

theorem PairedOffsets.transfer {c : ℝ} (form : Formulas S W)
    (b : ∀ i N z, S.b i N z = fitReading (B.fit i N).packet (Fin.last N) B.κ z)
    (two : TwoBoxes B.interval.family (B.l*K) K c)
    (forward : ∀ i N, ∀ y : ℝ, |y| ≤ S.R/8 → ∃ t : ℝ, |t| ≤ S.R/4 ∧
      fitReading (B.fit (i+B.l*K) N).packet (Fin.last N) B.κ t =
        fitReading (B.fit i (N+K)).packet (Fin.last (N+K)) B.κ y) :
    periodTransfer S (B.l*K) K O.price := by
  intro i N y hy
  have hR := S.pos
  have hy' : |S.R*y| ≤ S.R/8 := by
    rw [abs_mul,abs_of_pos hR,div_eq_mul_one_div S.R 8]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr hy) hR.le
  obtain ⟨t,ht,he⟩ := forward i N _ hy'
  refine ⟨t/S.R,abs_le.mp ?_,?_⟩
  · rw [abs_div,abs_of_pos hR,div_le_iff₀ hR]
    linarith only [ht]
  rw [mul_div_cancel₀ _ hR.ne',form.F_def,form.F_def,b,b,
    zA_identical (two.size i N) he]
  apply exponential_transfer
  have h := O.compare ht (by linarith only [hy',hR]) he
  rw [O.volume] at h
  rw [Disk.L,B.lattices.side]
  exact h

#print axioms XuGap.SelectedSector.zA_identical
#print axioms XuGap.SelectedSector.PairedOffsets.transfer
end XuGap.SelectedSector
