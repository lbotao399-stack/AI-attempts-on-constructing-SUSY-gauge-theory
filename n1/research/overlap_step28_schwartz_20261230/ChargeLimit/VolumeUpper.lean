import ChargeLimit.VolumeScale

/-! Read the coordinate section inside a ball of radius proportional to the group chord. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Gibbs

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

namespace Volume
open Tree (Vec)
open Chart (link)
open Chart.Coordinates (log link_continuous)
variable {a b J K : ℝ}

open Chart.Coordinates (locally small_param)

theorem cubic_upper : ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ d →
    mass r ≤ C * r^3 := by
  obtain ⟨b,J,hb,hj,hl⟩ := locally
  obtain ⟨a,ha,he⟩ := small_param
  have hp : chord (link 0) < b/2 := by simpa [chord] using half_pos hb
  obtain ⟨u,hu,h⟩ := Metric.mem_nhds_iff.mp
    (((continuous_chord.comp link_continuous).tendsto 0).eventually (gt_mem_nhds hp))
  let A := min a u
  have hA : 0 < A := lt_min ha hu
  refine ⟨b/2,J^3/A^3,half_pos hb,by positivity,fun r hr hd => ?_⟩
  have hi (g : SU2) : sectionAt A r g ⊆ ball (log g) (J*r) := by
    rintro v ⟨hv,hv'⟩
    change ‖g.val - (link v).val‖ < r at hv
    have ht : ‖v‖ < A := by rwa [mem_ball,dist_zero_right] at hv'
    have hs : chord (link v) < b/2 := h (show v ∈ ball (0:Vec) u by
      rw [mem_ball,dist_zero_right]
      exact ht.trans_le (min_le_right _ _))
    have hg : chord g < b := by
      have hy := norm_sub_le_norm_sub_add_norm_sub g.val (link v).val 1
      unfold chord at hs ⊢
      linarith only [hy,hv,hd,hs]
    have hf := hl g (link v) hg (hs.trans (half_lt_self hb))
    rw [he _ (ht.le.trans (min_le_left _ _))] at hf
    rw [mem_ball,dist_comm,dist_eq_norm]
    exact hf.trans_lt (mul_lt_mul_of_pos_left hv hj)
  have ho := upper_mass hA (mul_pos hj hr) hi
  rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos hA _),← mul_pow]
  exact ho

end Volume

end ChargeLimit.Gibbs
