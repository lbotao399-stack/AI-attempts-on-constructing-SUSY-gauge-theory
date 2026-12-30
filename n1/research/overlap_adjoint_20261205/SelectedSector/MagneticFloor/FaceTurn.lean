import SelectedSector.FaceBound
import SelectedSector.FaceWeight

/-! The same half-amplitude occurs after conjugating all the
second boundary links. The first links use the identity. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open ActualFiniteSU2OverlapU01
variable {ι : Type} [Fintype ι] {Y : Type} [MeasurableSpace Y]
    {μ : Measure Y} [SigmaFinite μ] {h : Y → ℂ} {A : Y → ι → SU2}

def turn (g : ι → SU2) (A : Y → ι → SU2) (x : Y) (i : ι) := g i * A x i * (g i)⁻¹

theorem face_turn {β : ℝ} (b : 0 ≤ β) (hi : Integrable h μ)
    (ha : Measurable A) (g : ι → SU2) :
    ‖facePairing μ h A (turn g A) (cutWeight β)‖ ≤ (facePairing μ h A A (cutWeight β)).re := by
  have ht : Measurable (turn g A) := by
    exact measurable_pi_lambda _ fun i =>
      (measurable_const.mul ((measurable_pi_apply i).comp ha)).mul measurable_const
  have hm := face_mixed hi ha ht (cut_weight_gram b)
  have he : facePairing μ h (turn g A) (turn g A) (cutWeight β) =
      facePairing μ h A A (cutWeight β) := by
    apply integral_congr_ae
    filter_upwards with p
    unfold turn
    rw [cut_weight_conj]
  rw [he] at hm
  linarith only [hm]

#print axioms XuGap.SelectedSector.turn
#print axioms XuGap.SelectedSector.face_turn
end XuGap.SelectedSector
