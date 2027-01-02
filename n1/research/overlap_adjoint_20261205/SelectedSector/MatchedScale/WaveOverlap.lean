import XuGap.ActualU03WaveFit948

/-! Occupied wave (6), Division periods §1. Both uniqueness
disks have the same centre. It is enough to compare the two tests
on their intersection. Neither a comparison of radii nor an equality
of the two off-disk extensions is needed. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open Metric ActualU03WaveFit948

structure WaveDisk where
  E : ℂ → ℂ
  r : ℝ
  pos : 0 < r
  cost : ∀ z ∈ closedBall (0:ℂ) (r/2), ‖E z‖ ≤ 3*r/32
  response : ∀ z ∈ closedBall (0:ℂ) (r/2), ∀ w ∈ closedBall (0:ℂ) (r/2),
    ‖E z-E w‖ ≤ (3/16:ℝ)*‖z-w‖

variable (D : WaveDisk)

theorem WaveDisk.unique :
    ∃! z, z ∈ closedBall (0:ℂ) (D.r/2) ∧ waveTest D.E z = 0 := by
  apply fitted_wave _ _ (by linarith only [D.pos])
  · exact fun z hz => (D.cost z hz).trans (by linarith only [D.pos])
  · exact fun z hz w hw => (D.response z hz w hw).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))

def WaveDisk.fitted : ℂ := Classical.choose D.unique.exists

theorem WaveDisk.measured :
    D.fitted ∈ closedBall (0:ℂ) (D.r/2) ∧ waveTest D.E D.fitted = 0 :=
  Classical.choose_spec D.unique.exists

theorem WaveDisk.bound : ‖D.fitted‖ ≤ 3*D.r/32 := by
  have e : D.E D.fitted = D.fitted := sub_eq_zero.mp D.measured.2
  have hc := D.cost D.fitted D.measured.1
  rwa [e] at hc

theorem WaveDisk.agree (F : WaveDisk)
    (eq : ∀ z ∈ closedBall (0:ℂ) (D.r/2), z ∈ closedBall (0:ℂ) (F.r/2) →
      waveTest D.E z = waveTest F.E z) : D.fitted = F.fitted := by
  rcases le_total D.r F.r with h|h
  · have hf : D.fitted ∈ closedBall (0:ℂ) (F.r/2) :=
      closedBall_subset_closedBall (by linarith only [h] : D.r/2 ≤ F.r/2) D.measured.1
    exact F.unique.unique ⟨hf,(eq _ D.measured.1 hf).symm.trans D.measured.2⟩ F.measured
  · have hd : F.fitted ∈ closedBall (0:ℂ) (D.r/2) :=
      closedBall_subset_closedBall (by linarith only [h] : F.r/2 ≤ D.r/2) F.measured.1
    exact D.unique.unique D.measured ⟨hd,(eq _ hd F.measured.1).trans F.measured.2⟩

#print axioms XuGap.SelectedSector.WaveDisk
#print axioms XuGap.SelectedSector.WaveDisk.unique
#print axioms XuGap.SelectedSector.WaveDisk.fitted
#print axioms XuGap.SelectedSector.WaveDisk.measured
#print axioms XuGap.SelectedSector.WaveDisk.bound
#print axioms XuGap.SelectedSector.WaveDisk.agree
end XuGap.SelectedSector
