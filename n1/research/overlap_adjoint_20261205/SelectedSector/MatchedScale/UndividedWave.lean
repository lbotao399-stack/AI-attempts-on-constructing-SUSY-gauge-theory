import SelectedSector.WaveOverlap

/-! Occupied readings (2) and wave (1),(6). Use the two paired
coefficients at the held identity. The estimate on the signed sum
is made before division by the common body. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open Metric ActualU03WaveFit948

structure WaveEstimate (body leg : ℂ → ℂ) where
  r : ℝ
  pos : 0 < r
  nonzero : ∀ z ∈ closedBall (0:ℂ) r, body z ≠ 0
  scalar : DifferentiableOn ℂ body (closedBall 0 r)
  marked : DifferentiableOn ℂ leg (closedBall 0 r)
  price : ∀ z ∈ closedBall (0:ℂ) r, ‖z * body z + leg z‖ ≤ 3*r/32 * ‖body z‖

variable {body leg : ℂ → ℂ} (h : WaveEstimate body leg)

def waveMap (body leg : ℂ → ℂ) (z : ℂ) := z + leg z / body z

theorem WaveEstimate.hol :
    DifferentiableOn ℂ (waveMap body leg) (closedBall 0 h.r) :=
  differentiableOn_id.add (h.marked.div h.scalar h.nonzero)

theorem WaveEstimate.cost (z : ℂ) (hz : z ∈ closedBall (0:ℂ) h.r) :
    ‖waveMap body leg z‖ ≤ 3*h.r/32 := by
  have hz₀ := h.nonzero z hz
  have e : waveMap body leg z * body z = z * body z + leg z := by
    rw [waveMap,add_mul,div_mul_cancel₀ _ hz₀]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz₀)
  rw [← norm_mul,e]
  exact h.price z hz

theorem WaveEstimate.slope (z : ℂ) (hz : z ∈ closedBall (0:ℂ) (h.r/2)) :
    ‖deriv (waveMap body leg) z‖ ≤ 3/16 := by
  have sub : closedBall z (h.r/2) ⊆ closedBall (0:ℂ) h.r :=
    closedBall_subset_closedBall' (by linarith only [mem_closedBall.mp hz])
  have h₁ := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (half_pos h.pos) (h.hol.diffContOnCl_ball sub)
    (fun w hw => h.cost w (sub (sphere_subset_closedBall hw)))
  exact h₁.trans_eq (by field_simp [h.pos.ne']; ring)

def WaveEstimate.disk : WaveDisk where
  E := waveMap body leg
  r := h.r
  pos := h.pos
  cost z hz := h.cost z (closedBall_subset_closedBall (half_le_self h.pos.le) hz)
  response _ hz _ hw :=
    (convex_closedBall (0:ℂ) (h.r/2)).norm_image_sub_le_of_norm_deriv_le
      (fun _ ha => h.hol.differentiableAt (closedBall_mem_nhds_of_mem
        (closedBall_subset_ball (half_lt_self h.pos) ha))) h.slope hw hz

theorem WaveEstimate.vanish : leg h.disk.fitted = 0 := by
  have ha := h.disk.measured
  have hb := h.nonzero h.disk.fitted (closedBall_subset_closedBall (half_le_self h.pos.le) ha.1)
  have he : h.disk.fitted + leg h.disk.fitted / body h.disk.fitted - h.disk.fitted = 0 := ha.2
  rw [add_sub_cancel_left,div_eq_zero_iff] at he
  exact he.resolve_right hb

theorem WaveEstimate.same (k : WaveEstimate body leg) : h.disk.fitted = k.disk.fitted :=
  h.disk.agree k.disk (fun _ _ _ => rfl)

#print axioms XuGap.SelectedSector.WaveEstimate
#print axioms XuGap.SelectedSector.waveMap
#print axioms XuGap.SelectedSector.WaveEstimate.hol
#print axioms XuGap.SelectedSector.WaveEstimate.cost
#print axioms XuGap.SelectedSector.WaveEstimate.slope
#print axioms XuGap.SelectedSector.WaveEstimate.disk
#print axioms XuGap.SelectedSector.WaveEstimate.vanish
#print axioms XuGap.SelectedSector.WaveEstimate.same
end XuGap.SelectedSector
